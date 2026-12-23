module
public import Quad.Space
public import Quad.MeanIso
public import Quad.SliceBias

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

open Module Finset
open scoped Classical

namespace Quad
namespace Slice

variable {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
variable [FiniteDimensional F U] [FiniteDimensional F V] [Fintype U] [Fintype V]

private theorem scale (S : Submodule F U) :
    (Fintype.card S : ℝ) * (2 : ℝ)^cod S = Fintype.card U := by
  have h : Fintype.card S * 2^cod S = Fintype.card U := by
    rw [Module.card_eq_pow_finrank (K := F) (V := S),
      Module.card_eq_pow_finrank (K := F) (V := U), ZMod.card,
      mul_comm, ← pow_add, cod, S.finrank_quotient_add_finrank]
  exact_mod_cast h

omit [FiniteDimensional F U] in
private theorem count_ranks (B : Family F U V) :
    (∑ x : V, ∑ u : fibre B x, (2 : ℝ)^finrank F (LinearMap.range (B u.val))) =
      (Fintype.card U : ℝ) * Fintype.card V := by
  have swap (x : V) :
      (∑ u : fibre B x, (2 : ℝ)^finrank F (LinearMap.range (B u.val))) =
        ∑ u : U, if x ∈ LinearMap.ker (B u) then
          (2 : ℝ)^finrank F (LinearMap.range (B u)) else 0 := by
    rw [sum_sub _ (fun u => (2 : ℝ)^finrank F (LinearMap.range (B u)))]
    exact sum_congr rfl fun u _ => if_congr Iff.rfl rfl rfl
  simp_rw [swap]
  rw [sum_comm]
  have single (u : U) :
      (∑ x : V, if x ∈ LinearMap.ker (B u) then
        (2 : ℝ)^finrank F (LinearMap.range (B u)) else 0) = Fintype.card V := by
    have he : cod (LinearMap.ker (B u)) = finrank F (LinearMap.range (B u)) :=
      (B u).quotKerEquivRange.finrank_eq
    rw [← sum_sub _ (fun _ => (2 : ℝ)^finrank F (LinearMap.range (B u))),
      sum_const, card_univ, nsmul_eq_mul, ← he, scale]
  simp_rw [single]
  rw [sum_const, card_univ, nsmul_eq_mul]

omit [FiniteDimensional F V] in
private theorem count_cods (B : Family F U V) :
    (∑ x : V, (Fintype.card ↥(fibre B x) : ℝ) * (2 : ℝ)^cod (fibre B x)) =
      (Fintype.card U : ℝ) * Fintype.card V := by
  simp_rw [scale]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- The two exponential moments on the incidence set have the same
total mass. A fibre with at most the weighted average suffices. -/
theorem choose_point {q : V → Dual F U} {B : Family F U V} (hp : Polar q B)
    (hn : (zeros q).Nonempty) :
    ∃ x : V, 2 * (∑ u : fibre B x, (2 : ℝ)^finrank F (LinearMap.range (B u.val))) +
      12 * ((Fintype.card ↥(fibre B x) : ℝ) * (2 : ℝ)^cod (fibre B x)) ≤
      14 * ((Fintype.card V : ℝ) / (zeros q).ncard)^2 * (Fintype.card ↥(fibre B x) : ℝ) := by
  have hpos : 0 < ((zeros q).ncard : ℝ) := by exact_mod_cast ((Set.ncard_pos (zeros q).toFinite).mpr hn)
  have hm : (Fintype.card U : ℝ) * Fintype.card V ≤
      ((Fintype.card V : ℝ) / (zeros q).ncard)^2 *
        ∑ x : V, (Fintype.card ↥(fibre B x) : ℝ) := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (bias hp) (Nat.cast_nonneg (Fintype.card V) :
      (0 : ℝ) ≤ Fintype.card V)]
  by_contra! h
  have ht := sum_lt_sum_of_nonempty univ_nonempty (fun x _ => h x)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, count_ranks, count_cods] at ht
  linarith only [hm, ht]

private theorem tangent {a : ℝ} (ha : 0 < a) (j : ℕ) :
    (j : ℝ) * Real.log 2 * a^2 ≤ 2 * Real.log a * a^2 + (2 : ℝ)^j - a^2 := by
  have t := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)^j / a^2 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at t
  push_cast at t
  have h := (le_div_iff₀ (sq_pos_of_pos ha)).mp
    (show (j : ℝ) * Real.log 2 - 2 * Real.log a + 1 ≤ (2 : ℝ)^j / a^2 by linarith)
  linarith only [h]

/-- Apply the logarithm tangent bound with weights 2 and 12.
The two weighted error terms cancel at the selected fibre. -/
private theorem weighted {ι : Type} [Fintype ι] [Nonempty ι] {a : ℝ} (ha : 0 < a)
    (f : ι → ℕ) (s c : ℕ) (hc : c * Fintype.card ι ≤ 2 * ∑ i, f i)
    (hw : 2 * (∑ i, (2 : ℝ)^f i) + 12 * ((Fintype.card ι : ℝ) * (2 : ℝ)^s) ≤
      14 * a^2 * (Fintype.card ι : ℝ)) :
    (c : ℝ) + 12 * (s : ℝ) ≤ 28 * Real.logb 2 a := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht := sum_le_sum (s := univ) (fun i _ => tangent ha (f i))
  rw [← sum_mul, ← sum_mul, sum_sub_distrib, sum_add_distrib, sum_const, sum_const,
    card_univ, nsmul_eq_mul, nsmul_eq_mul] at ht
  have hs := mul_le_mul_of_nonneg_left (tangent ha s) (Nat.cast_nonneg (Fintype.card ι) :
    (0 : ℝ) ≤ Fintype.card ι)
  have hr : (c : ℝ) * Fintype.card ι ≤ 2 * ∑ i, (f i : ℝ) := by exact_mod_cast hc
  have hr' := mul_le_mul_of_nonneg_right hr (show 0 ≤ Real.log 2 * a^2 by positivity)
  rw [Real.logb, ← mul_div_assoc, le_div_iff₀ h₂]
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card ι : ℝ) * a^2 by positivity)
  linarith only [hr', ht, hs, hw]

end Slice

/-- A first simultaneous isotropic restriction with the weighted density cost. -/
theorem first_slice : FirstSlice := by
  intro U V _ _ _ _ _ _ q B hp hn
  let _ : Finite U := Module.finite_of_finite F
  let _ : Finite V := Module.finite_of_finite F
  let _ : Fintype U := Fintype.ofFinite _
  let _ : Fintype V := Fintype.ofFinite _
  obtain ⟨x, hx⟩ := Slice.choose_point hp hn
  let S := Slice.fibre B x
  let C : Family F S V := B.comp S.subtype
  have ha : IsAlt C := fun u => Slice.alternating hp u.val
  obtain ⟨H, hr, hv⟩ := mean_iso C ha
  refine ⟨S, H, ?_, fun u hu y hy z hz => hv ⟨u, hu⟩ Submodule.mem_top y hy z hz⟩
  rw [LogLoss, Nat.card_eq_fintype_card]
  have hpos : 0 < ((zeros q).ncard : ℝ) := by exact_mod_cast ((Set.ncard_pos (zeros q).toFinite).mpr hn)
  exact Slice.weighted (by positivity) (fun u : S => finrank F (LinearMap.range (C u)))
    (cod S) (cod H) hr hx

end Quad

#print axioms Quad.first_slice
