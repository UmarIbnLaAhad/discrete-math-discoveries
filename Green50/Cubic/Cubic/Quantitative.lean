module

public import Quad.Criterion
import all Quad.TangentMatrix

/-! A quantitative rectangle bound from an exterior cohomology class. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Finset Module MvPolynomial
open Quad Quad.Ext
namespace Cubic
variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder J]

private def Budget (B : T3 I J) (n : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (_ : IsAlgClosed K) (_ : CharP K 2)
    (S : Submodule K (I → K)) (H : Submodule K (J → K)),
    cod S + cod H ≤ 2*n ∧ Rect B S H H

open Quad.Ext.Tangent in
/-- The radical costs at most twice the remaining degree. Coordinate
derivations give at least as many directions as independent parameters. -/
private theorem finish [Field K] [CharP K 2] [Algebra F K] [IsAlgClosed K]
    (B : T3 I J) (ha : AltArray B) (a : I → K) (S : Finset I) {k n : ℕ}
    (hk : k + 2*Fintype.card I ≤ n + 2*S.card)
    (hi : AlgebraicIndependent F (fun i : ↥S => a i.val))
    (h : bad k (matrix B a)) : Budget B n := by
  classical
  have hdiag (j : J) : matrix B a j j = 0 := by simp [matrix,ha.1]
  have hsym (i j : J) : matrix B a i j = matrix B a j i := by
    unfold matrix
    exact sum_congr rfl fun l _ => by rw [ha.2 l i j]
  have hr := rank_limited _ hdiag hsym h
  let L := IntermediateField.adjoin F (Set.range a)
  let b : I → L := fun i => ⟨a i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  have hb : IntermediateField.adjoin F (Set.range b) = ⊤ := by
    apply IntermediateField.map_injective L.val
    rw [IntermediateField.adjoin_map, IntermediateField.map_top,
      IntermediateField.fieldRange_val, ← Set.range_comp]
    rfl
  have hi' : AlgebraicIndependent F (fun i : ↥S => b i.val) :=
    AlgebraicIndependent.of_comp L.val hi
  have : Algebra.EssFiniteType F L :=
    IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_of_finite (Set.finite_range a))
  obtain ⟨T,hcard,d,hd⟩ := tangent_deriv b hb S hi'
  let p (i : ↥T) (l : I) := (d i (b l) : K)
  have left (c : ↥T → K) (j : ↥T) : directions p c j.val = c j := by
    change (∑ i : ↥T, c i * (d i (b j.val) : K)) = c j
    simp [hd, apply_ite]
  have inj : Function.Injective (directions p) := by
    intro c v h
    funext j
    rw [← left c j, ← left v j, h]
  refine ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,
    LinearMap.range (directions p),along (matrix B a),?_,?_⟩
  · have hc : cod (along (matrix B a)) = rankMat (matrix B a) :=
      (Matrix.toLin' (Matrix.of (matrix B a))).quotKerEquivRange.finrank_eq
    rw [hc]
    have hdim := (LinearMap.range (directions p)).finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj inj,finrank_pi,finrank_pi,Fintype.card_coe] at hdim
    unfold cod
    omega
  · rintro _ ⟨c,rfl⟩ x hx y hy
    exact ev_directions B p c x y fun i => diff_vanish B ha L b (d i) x y hx hy

variable [DecidableEq I]

/-- The remaining degree k plus twice the number of coordinates lost
to algebraic specialization is at most the initial budget n. -/
private def Remains (B : T3 I J) (n : ℕ) (P : Finset I) : Prop :=
  ∀ (K : Type) [Field K] [Algebra F K] [IsAlgClosed K] [CharP K 2]
    (a : I → K) (S : Finset I) (k : ℕ), Disjoint S P →
    k + 2*Fintype.card I ≤ n + 2*(S.card + P.card) →
    AlgebraicIndependent F (fun i : ↥S => a i.val) →
    bad k (matrix B (point P a)) → Budget B n

private theorem extend_closed (B : T3 I J) (n : ℕ) (P : Finset I) (h : Remains B n P)
    [Field K] [Algebra F K] [CharP K 2] (a : I → K) (S : Finset I) (k : ℕ)
    (hd : Disjoint S P) (hk : k + 2*Fintype.card I ≤ n + 2*(S.card + P.card))
    (hi : AlgebraicIndependent F (fun i : ↥S => a i.val))
    (hw : bad k (matrix B (point P a))) : Budget B n := by
  let L := AlgebraicClosure K
  let f := IsScalarTower.toAlgHom F K L
  have h' : AlgebraicIndependent F (fun j : ↥S => algebraMap K L (a j.val)) :=
    hi.map' (f:=f) f.injective
  exact h L (fun i => algebraMap K L (a i)) S k hd hk h' (close_point B hw)

private theorem specialize_all (B : T3 I J) (ha : AltArray B) (n : ℕ)
    (P : Finset I) : Remains B n P := by
  induction P using Finset.induction_on with
  | empty =>
    intro K _ _ _ _ a S k _ hk hi h
    rw [card_empty,add_zero] at hk
    have he : point ∅ a = fun i => (C (a i) : MvPolynomial I K) := by
      funext i
      simp [point]
    rw [he,← map_matrix C B a] at h
    exact finish B ha a S hk hi (bad_constant _ h)
  | @insert i P hip ih =>
    intro K _ _ _ _ a S k hs hk hi h
    have his : i ∉ S := fun h => disjoint_left.mp hs h (mem_insert_self _ _)
    have hp : Disjoint S P := hs.mono_right (subset_insert _ _)
    rw [card_insert_of_notMem hip] at hk
    obtain ⟨z,hz⟩ := h
    by_cases ht : killed i (matrix B (point (insert i P) a)) z
    · obtain ⟨b,l,hl,hw⟩ := root_step i _ z (k:=k) hz ht
      rw [map_matrix,put_point P hip] at hw
      exact ih K _ S l hp (by omega) (put_free a S his b hi) hw
    · have hw := generic_step i _ z (k:=k) hz ht
      rw [map_matrix,gen_point P hip] at hw
      refine extend_closed B n P ih (fresh a i) (insert i S) k ?_ ?_ (fresh_free a S i his hi) hw
      · exact disjoint_insert_left.mpr ⟨hip,hp⟩
      · rw [card_insert_of_notMem his]
        omega

omit [DecidableEq I] in
/-- Over an algebraically closed field of characteristic two, a degree-k
obstruction yields a rectangle of total codimension at most 2k. -/
theorem of_bad (B : T3 I J) (ha : AltArray B) {k : ℕ} (hz : bad k (universal B)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (_ : IsAlgClosed K) (_ : CharP K 2)
      (S : Submodule K (I → K)) (H : Submodule K (J → K)),
      cod S + cod H ≤ 2*k ∧ Rect B S H H := by
  classical
  have he : (MvPolynomial.X : I → MvPolynomial I F) = point univ (fun _ => (0:F)) := by
    funext i
    simp [point]
  unfold universal at hz
  rw [he] at hz
  refine extend_closed B k univ (specialize_all B ha k univ) (fun _ => (0:F)) ∅ k
    (by simp) ?_ algebraicIndependent_empty_type hz
  simp

end Cubic

#print axioms Cubic.of_bad

