module
public import Quad.Slice

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

open Module Finset
open scoped Classical

namespace Quad
namespace TwoFirst
open Slice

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

omit [FiniteDimensional F U] in
/-- Counting with equal weights controls both costs individually.
The codimension contribution of each fibre is exactly the size of U. -/
private theorem choose {q : V → Dual F U} {B : Family F U V} (hp : Polar q B)
    (hn : (zeros q).Nonempty) :
    ∃ x : V, (∑ u : fibre B x, (2 : ℝ)^finrank F (LinearMap.range (B u.val))) +
      (Fintype.card U : ℝ) ≤
      2 * ((Fintype.card V : ℝ) / (zeros q).ncard)^2 * (Fintype.card ↥(fibre B x) : ℝ) := by
  have hpos : 0 < ((zeros q).ncard : ℝ) := by
    exact_mod_cast ((Set.ncard_pos (zeros q).toFinite).mpr hn)
  have hm : (Fintype.card U : ℝ) * Fintype.card V ≤
      ((Fintype.card V : ℝ) / (zeros q).ncard)^2 *
        ∑ x : V, (Fintype.card ↥(fibre B x) : ℝ) := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (bias hp) (Nat.cast_nonneg (Fintype.card V) :
      (0 : ℝ) ≤ Fintype.card V)]
  by_contra! h
  have ht := sum_lt_sum_of_nonempty univ_nonempty (fun x _ => h x)
  rw [← mul_sum, sum_add_distrib, count_ranks, sum_const, card_univ, nsmul_eq_mul] at ht
  linarith only [hm, ht]

private theorem estimate {ι : Type} [Fintype ι] {a : ℝ} (ha : 0 < a) (f : ι → ℕ)
    (hf : (∑ i, (2 : ℝ)^f i) ≤ 2 * a^2 * (Fintype.card ι : ℝ)) :
    (∑ i, (f i : ℝ)) ≤ (2 * Real.logb 2 a + 1) * (Fintype.card ι : ℝ) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : Real.log (2 * a^2) = (2 * Real.logb 2 a + 1) * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, add_mul, one_mul,
      mul_assoc, Real.logb, div_mul_cancel₀ _ h₂.ne']
    push_cast
    ring
  have tangent (j : ℕ) : (j : ℝ) * Real.log 2 * (2 * a^2) ≤
      (2 * Real.logb 2 a + 1) * Real.log 2 * (2 * a^2) + (2 : ℝ)^j - 2 * a^2 := by
    have t := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)^j / (2 * a^2) by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, hb] at t
    have u := (le_div_iff₀ (show 0 < 2 * a^2 by positivity)).mp
      (show (j : ℝ) * Real.log 2 - (2 * Real.logb 2 a + 1) * Real.log 2 + 1 ≤
          (2 : ℝ)^j / (2 * a^2) by linarith only [t])
    linarith only [u]
  have ht := sum_le_sum (s := univ) (fun i _ => tangent (f i))
  rw [← sum_mul, ← sum_mul, sum_sub_distrib, sum_add_distrib, sum_const, sum_const,
    card_univ, nsmul_eq_mul, nsmul_eq_mul] at ht
  apply le_of_mul_le_mul_right _ (show 0 < Real.log 2 * (2 * a^2) by positivity)
  linarith only [ht, hf]

private theorem separate {ι : Type} [Fintype ι] [Nonempty ι] {a : ℝ} (ha : 0 < a)
    (f : ι → ℕ) (s c : ℕ) (hc : c * Fintype.card ι ≤ 2 * ∑ i, f i)
    (hw : (∑ i, (2 : ℝ)^f i) + (Fintype.card ι : ℝ) * (2 : ℝ)^s ≤
      2 * a^2 * (Fintype.card ι : ℝ)) :
    (c : ℝ) ≤ 4 * Real.logb 2 a + 2 ∧ (s : ℝ) ≤ 2 * Real.logb 2 a + 1 := by
  have hp : 0 < (Fintype.card ι : ℝ) := by positivity
  constructor
  · have ht := estimate ha f ((le_add_of_nonneg_right (by positivity)).trans hw)
    have hcr : (c : ℝ) * Fintype.card ι ≤ 2 * ∑ i, (f i : ℝ) := by exact_mod_cast hc
    apply le_of_mul_le_mul_right _ hp
    linarith only [ht, hcr]
  · have ht := estimate ha (fun _ : ι => s) (by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact (le_add_of_nonneg_left (by positivity)).trans hw)
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm] at ht
    exact le_of_mul_le_mul_right ht hp

end TwoFirst

/-- Initial restriction for the two-summand argument. The codimensions of the
isotropic space and the parameter space are bounded separately. -/
theorem two_first {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [FiniteDimensional F U] [FiniteDimensional F V] (q : V → Module.Dual F U)
    (B : Family F U V) (hq : Polar q B) (ha : (zeros q).Nonempty) :
    ∃ (S : Submodule F U) (H : Submodule F V),
      (cod H : ℝ) ≤ 4 * LogLoss (zeros q) + 2 ∧
      (cod S : ℝ) ≤ 2 * LogLoss (zeros q) + 1 ∧ Vanish B S H := by
  let _ : Finite U := Module.finite_of_finite F
  let _ : Finite V := Module.finite_of_finite F
  let _ : Fintype U := Fintype.ofFinite _
  let _ : Fintype V := Fintype.ofFinite _
  obtain ⟨x, hx⟩ := TwoFirst.choose hq ha
  let S := Slice.fibre B x
  let C : Family F S V := B.comp S.subtype
  have hc : IsAlt C := fun u => Slice.alternating hq u.val
  obtain ⟨H, hr, hv⟩ := mean_iso C hc
  rw [← TwoFirst.scale S] at hx
  have hpos : 0 < ((zeros q).ncard : ℝ) := by
    exact_mod_cast ((Set.ncard_pos (zeros q).toFinite).mpr ha)
  have hd : 0 < (Fintype.card V : ℝ) / (zeros q).ncard := by positivity
  obtain ⟨hH, hS⟩ := TwoFirst.separate hd (fun u : S => finrank F (LinearMap.range (C u)))
    (cod S) (cod H) hr hx
  rw [LogLoss, Nat.card_eq_fintype_card]
  exact ⟨S, H, hH, hS, fun u hu y hy z hz => hv ⟨u, hu⟩ Submodule.mem_top y hy z hz⟩

end Quad

#print axioms Quad.two_first
