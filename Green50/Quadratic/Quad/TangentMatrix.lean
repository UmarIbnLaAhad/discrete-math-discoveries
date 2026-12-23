module
public import Quad.Ext
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

open Module Finset
open scoped Classical

namespace Quad.Ext
namespace Tangent

variable {I J K : Type} [Fintype I] [Fintype J] [Field K] [Algebra F K]

/-- Differentiating the coordinates in any L-basis of K gives a connection.
Only scalars from L are differentiated. -/
private theorem connection (L : IntermediateField F K) (d : Derivation F L L) :
    ∃ D : K →+ K, ∀ (c : L) (z : K), D ((c : K) * z) = (d c : K) * z + c * D z := by
  let b := Module.Free.chooseBasis L K
  let f (x : K) := b.repr.symm (Finsupp.mapRange d (map_zero d) (b.repr x))
  have hadd (x y : K) : f (x + y) = f x + f y := by
    apply b.repr.injective
    simp only [f, map_add, LinearEquiv.apply_symm_apply]
    refine Finsupp.ext fun i => ?_
    simp only [Finsupp.mapRange_apply, Finsupp.add_apply, map_add]
  refine ⟨AddMonoidHom.mk' f hadd, fun c z => ?_⟩
  change f (c • z) = d c • z + c • f z
  apply b.repr.injective
  simp only [f, map_add, map_smul, LinearEquiv.apply_symm_apply]
  refine Finsupp.ext fun i => ?_
  simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, Finsupp.add_apply,
    smul_eq_mul, Derivation.leibniz]
  rw [add_comm, mul_comm (d c)]

omit [Fintype J] in
private theorem diff_entry (B : T3 I J) (L : IntermediateField F K) (a : I → L)
    (d : Derivation F L L) (D : K →+ K)
    (hD : ∀ (c : L) (z : K), D ((c : K) * z) = (d c : K) * z + c * D z)
    (i j : J) (z : K) :
    D (matrix B (fun l => (a l : K)) i j * z) =
      matrix B (fun l => (d (a l) : K)) i j * z +
      matrix B (fun l => (a l : K)) i j * D z := by
  have cast (v : I → L) :
      matrix B (fun l => (v l : K)) i j = (↑(matrix B v i j) : K) := by
    simp only [matrix, IntermediateField.coe_sum, IntermediateField.coe_mul]
    rfl
  have diff : d (matrix B a i j) = matrix B (fun l => d (a l)) i j := by
    simp only [matrix, map_sum, Derivation.leibniz, Derivation.map_algebraMap,
      mul_zero, zero_add, smul_eq_mul]
    exact sum_congr rfl fun l _ => mul_comm _ _
  rw [cast, hD, diff, cast (fun l => d (a l))]

private theorem ev_matrix (B : T3 I J) (u : I → K) (x y : J → K) :
    ev B u x y = ∑ i, x i * ∑ j, matrix B u i j * y j := by
  unfold ev matrix
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  ring

omit [Algebra F K] in
private theorem along_sum [LinearOrder J] {M : J → J → K} {x : J → K}
    (hx : x ∈ along M) (i : J) : ∑ j, M i j * x j = 0 := by
  have h : Matrix.toLin' (Matrix.of M) x = 0 := hx
  simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using congrFun h i

/-- Differentiate the radical equation, then pair with a second radical
vector. Symmetry annihilates the term containing the derivative of y. -/
private theorem diff_vanish [LinearOrder J] (B : T3 I J) (ha : AltArray B)
    (L : IntermediateField F K) (a : I → L) (d : Derivation F L L) (x y : J → K)
    (hx : x ∈ along (matrix B (fun i => (a i : K))))
    (hy : y ∈ along (matrix B (fun i => (a i : K)))) :
    ev B (fun i => (d (a i) : K)) x y = 0 := by
  obtain ⟨D, hD⟩ := connection L d
  let M := matrix B (fun i => (a i : K))
  let N := matrix B (fun i => (d (a i) : K))
  have he (i : J) :
      x i * (∑ j, N i j * y j) + x i * (∑ j, M i j * D (y j)) = 0 := by
    have h := congrArg D (along_sum hy i)
    rw [map_sum, map_zero] at h
    simp_rw [diff_entry B L a d D hD] at h
    rw [← mul_add, ← sum_add_distrib]
    exact mul_eq_zero_of_right _ h
  have col (j : J) : ∑ i, x i * M i j = 0 := by
    refine (sum_congr rfl (fun i _ => ?_)).trans (along_sum hx j)
    rw [mul_comm]
    unfold M matrix
    congr 1
    exact sum_congr rfl fun l _ => by rw [ha.2 l i j]
  have hz : (∑ i, x i * ∑ j, M i j * D (y j)) = 0 := by
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    exact sum_eq_zero fun j _ => by rw [← sum_mul, col, zero_mul]
  have hs := sum_eq_zero (s := univ) (fun i _ => he i)
  rw [sum_add_distrib, hz, add_zero] at hs
  rw [ev_matrix]
  exact hs

private def directions {T : Finset I} (p : ↥T → I → K) : (↥T → K) →ₗ[K] (I → K) where
  toFun c l := ∑ i : ↥T, c i * p i l
  map_add' v w := by
    funext l
    simp [add_mul, sum_add_distrib]
  map_smul' a v := by
    funext l
    simp [mul_assoc, mul_sum]

private theorem ev_directions (B : T3 I J) {T : Finset I} (p : ↥T → I → K)
    (c : ↥T → K) (x y : J → K) (h : ∀ i, ev B (p i) x y = 0) :
    ev B (directions p c) x y = 0 := by
  let C (l : I) : K := ∑ i, ∑ j, x i * y j * algebraMap F K (B l i j)
  have e (u : I → K) : ev B u x y = ∑ l, u l * C l := by
    simp only [ev, C, mul_sum, mul_assoc]
  rw [e]
  change (∑ l, (∑ i : ↥T, c i * p i l) * C l) = 0
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [← mul_sum, ← e, h, mul_zero]

end Tangent

open Tangent in
/-- The independent tangent directions of a low-rank pencil vanish together
on its radical over the ambient extension field. -/
theorem tangent_matrix {I J K : Type} [Fintype I] [Fintype J] [DecidableEq I] [LinearOrder J]
    [Field K] [Algebra F K] (B : T3 I J) (ha : AltArray B) (L : IntermediateField F K)
    (a : I → L) (T : Finset I) (d : ↥T → Derivation F L L)
    (hd : ∀ i j : ↥T, d i (a j.val) = if i = j then 1 else 0)
    (hr : rankMat (matrix B (fun i => (a i : K))) < 4 * T.card) :
    UniformBound K B := by
  let p (i : ↥T) (l : I) := (d i (a l) : K)
  have left (c : ↥T → K) (j : ↥T) : directions p c j.val = c j := by
    change (∑ i : ↥T, c i * (d i (a j.val) : K)) = c j
    simp [hd, apply_ite]
  have hi : Function.Injective (directions p) := by
    intro c b h
    funext j
    rw [← left c j, ← left b j, h]
  let M := matrix B (fun i => (a i : K))
  refine ⟨LinearMap.range (directions p), along M, ?_, ?_⟩
  · have hc : cod (along M) = rankMat M :=
      (Matrix.toLin' (Matrix.of M)).quotKerEquivRange.finrank_eq
    rw [hc, LinearMap.finrank_range_of_inj hi, finrank_pi, Fintype.card_coe]
    exact hr
  · rintro _ ⟨c, rfl⟩ x hx y hy
    exact ev_directions B p c x y fun i => diff_vanish B ha L a (d i) x y hx hy

end Quad.Ext

#print axioms Quad.Ext.tangent_matrix
