module
public import Quad.Space

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

open Module Finset
open scoped Classical

namespace Quad.Slice

variable {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
variable {q : V → Dual F U} {B : Family F U V}

/-- Parameters for which the evaluation at x vanishes. -/
def fibre (B : Family F U V) (x : V) : Submodule F U := LinearMap.ker (B.flip x)

theorem alternating (hp : Polar q B) : IsAlt B := by
  intro u x
  have hx : x + x = 0 := by rw [← two_smul F x, show (2 : F) = 0 by decide, zero_smul]
  rw [← hp, hx]
  calc
    _ = (q x u + q x u) + (q 0 u + q 0 u) := by abel
    _ = 0 := by rw [twice, twice, zero_add]

private def phase (a : F) : ℝ := if a = 0 then 1 else -1

private theorem phase_add (a b : F) : phase (a + b) = phase a * phase b := by
  have h : ∀ c : F, c = 0 ∨ c = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp [phase, twice]

variable [Fintype U] [Fintype V]

theorem sum_sub (S : Submodule F U) (g : U → ℝ) :
    (∑ u : S, g u.val) = ∑ u : U, if u ∈ S then g u else 0 := by
  rw [← sum_filter]
  exact (Finset.sum_subtype _ (p := fun u => u ∈ S) (by simp) g).symm

private theorem orthogonal (l : Dual F U) :
    (∑ u : U, phase (l u)) = if l = 0 then (Fintype.card U : ℝ) else 0 := by
  by_cases h : l = 0
  · simp [h, phase]
  rw [ite_eq_right h]
  obtain ⟨w, hw⟩ : ∃ w, l w ≠ 0 := by
    by_contra! he
    exact h (LinearMap.ext he)
  have hφ : phase (l w) = -1 := ite_eq_right hw
  have e : (∑ u : U, phase (l (w + u))) = ∑ u : U, phase (l u) :=
    Fintype.sum_equiv (Equiv.addLeft w) _ _ (fun _ => rfl)
  simp_rw [map_add, phase_add, hφ, ← mul_sum] at e
  linarith

omit [Fintype U] in
private theorem bound_shift (hp : Polar q B) (v : V) (u : U) :
    (∑ x : V, phase ((q (v + x) + q x) u)) ≤
      if u ∈ fibre B v then (Fintype.card V : ℝ) else 0 := by
  have he (x : V) : (q (v + x) + q x) u = (q v u + q 0 u) + B u v x := by
    rw [LinearMap.add_apply, ← hp]
    symm
    calc
      _ = q (v + x) u + q x u + (q v u + q v u) + (q 0 u + q 0 u) := by abel
      _ = _ := by rw [twice, twice, add_zero, add_zero]
  have hm : u ∈ fibre B v ↔ B u v = 0 := Iff.rfl
  simp_rw [he, phase_add (q v u + q 0 u), ← mul_sum, orthogonal (B u v), hm]
  split
  · apply mul_le_of_le_one_left (by positivity)
    unfold phase
    split <;> norm_num
  · simp

/-- Counting equal-value pairs gives the bias lower bound, without
normalizing the constant term of the quadratic map. -/
theorem bias (hp : Polar q B) :
    ((zeros q).ncard : ℝ)^2 * (Fintype.card U : ℝ) ≤
    (Fintype.card V : ℝ) * ∑ x : V, (Fintype.card ↥(fibre B x) : ℝ) := by
  let e (x : V) : ℝ := if q x = 0 then 1 else 0
  have esum : (∑ x : V, e x) = (zeros q).ncard := by
    unfold e zeros
    rw [sum_boole, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [Set.mem_ofPred_eq]
  have low (x y : V) : e x * e y * (Fintype.card U : ℝ) ≤ ∑ u : U, phase ((q y + q x) u) := by
    rw [orthogonal]
    by_cases hx : q x = 0 <;> by_cases hy : q y = 0 <;>
      simp [e, hx, hy]
    split <;> positivity
  calc
    _ = ∑ x : V, ∑ y : V, e x * e y * (Fintype.card U : ℝ) := by
      simp_rw [← sum_mul, ← mul_sum, ← sum_mul, esum, pow_two]
    _ ≤ ∑ x : V, ∑ y : V, ∑ u : U, phase ((q y + q x) u) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => low x y
    _ = ∑ x : V, ∑ v : V, ∑ u : U, phase ((q (v + x) + q x) u) := by
      refine sum_congr rfl fun x _ => ?_
      exact (Fintype.sum_equiv (Equiv.addRight x) _ _ (fun _ => rfl)).symm
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun v _ => ?_
      rw [sum_comm]
      refine le_trans (sum_le_sum fun u _ => bound_shift hp v u) ?_
      rw [← sum_sub (fibre B v) (fun _ => (Fintype.card V : ℝ)), sum_const,
        card_univ, nsmul_eq_mul, mul_comm]

end Quad.Slice
