module

public import Quad.SpecInd
public import Quad.SpecRoot
public import Quad.SpecGeneric
public import Quad.SpecField
public import Quad.SpecEnd
public import Quad.Tangent
public import Quad.RankStep
public import Quad.Boolean

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Finset MvPolynomial
namespace Quad.Ext
variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder J] [DecidableEq I]

/-- The algebraic closure is taken only after the extra variable has
been adjoined to the current coefficient field. -/
theorem close_point [Field K] [Algebra F K] (B : T3 I J)
    {P : Finset I} {a : I → K} {k : ℕ} (h : bad k (matrix B (point P a))) :
    bad k (matrix B (point P (fun i => algebraMap K (AlgebraicClosure K) (a i)))) := by
  have hh := bad_field (algebraMap K (AlgebraicClosure K)) _ h
  rw [map_matrix,ext_point] at hh
  exact hh

omit [DecidableEq I] in
theorem finish_point [Field K] [CharP K 2] [Algebra F K] [IsAlgClosed K]
    (B : T3 I J) (ha : AltArray B) (a : I → K) (S : Finset I) {k : ℕ}
    (hk : k < 2*S.card)
    (hi : AlgebraicIndependent F (fun i : ↥S => a i.val))
    (h : bad k (matrix B a)) : ExtensionBound B := by
  have hd (j : J) : matrix B a j j = 0 := by simp [matrix,ha.1]
  have hs (i j : J) : matrix B a i j = matrix B a j i := by
    unfold matrix
    exact sum_congr rfl fun l _ => by rw [ha.2 l i j]
  have hr := rank_limited _ hd hs h
  exact ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,
    tangent_bound B ha a S hi (by omega)⟩

def Survives (B : T3 I J) (P : Finset I) : Prop :=
  ∀ (K : Type) [Field K] [Algebra F K] [IsAlgClosed K] [CharP K 2]
    (a : I → K) (S : Finset I) (k : ℕ), Disjoint S P →
    k < 2*(S.card + P.card) →
    AlgebraicIndependent F (fun i : ↥S => a i.val) →
    bad k (matrix B (point P a)) → ExtensionBound B

private theorem use_closed (B : T3 I J) (P : Finset I) (h : Survives B P)
    [Field K] [Algebra F K] [CharP K 2] (a : I → K) (S : Finset I) (k : ℕ)
    (hd : Disjoint S P) (hk : k < 2*(S.card+P.card))
    (hi : AlgebraicIndependent F (fun i : ↥S => a i.val))
    (hw : bad k (matrix B (point P a))) : ExtensionBound B := by
  let L := AlgebraicClosure K
  let f := IsScalarTower.toAlgHom F K L
  have h' : AlgebraicIndependent F (fun j : ↥S => algebraMap K L (a j.val)) :=
    hi.map' (f:=f) f.injective
  exact h L (fun i => algebraMap K L (a i)) S k hd hk h' (close_point B hw)

/-- In the generic branch an independent coefficient is gained. In the
algebraic branch we give up a variable and save two exterior degrees. -/
theorem all_points (B : T3 I J) (ha : AltArray B) (P : Finset I) : Survives B P := by
  induction P using Finset.induction_on with
  | empty =>
    intro K _ _ _ _ a S k _ hk hi h
    rw [card_empty,add_zero] at hk
    have he : point ∅ a = fun i => (C (a i) : MvPolynomial I K) := by
      funext i
      simp [point]
    rw [he,← map_matrix C B a] at h
    exact finish_point B ha a S hk hi (bad_constant _ h)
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
      refine use_closed B P ih (fresh a i) (insert i S) k ?_ ?_ (fresh_free a S i his hi) hw
      · exact disjoint_insert_left.mpr ⟨hip,hp⟩
      · rw [card_insert_of_notMem his]
        omega

omit [DecidableEq I] in
theorem exterior_criterion (B : T3 I J) (ha : AltArray B) (hz : NoZero B) :
    ExtensionBound B := by
  classical
  obtain ⟨k,hk,h⟩ := bad_of_no_zero B ha hz
  have he : (MvPolynomial.X : I → MvPolynomial I F) = point univ (fun _ => (0:F)) := by
    funext i
    simp [point]
  unfold universal at h
  rw [he] at h
  refine use_closed B univ (all_points B ha univ) (fun _ => (0:F)) ∅ k (by simp) ?_ ?_ h
  · simpa using hk
  · exact algebraicIndependent_empty_type

end Quad.Ext
#print axioms Quad.Ext.exterior_criterion
