import Subsets.Power
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
OEIS A400093, second conjecture and the additional question a(n)>n.
The superpolynomial lower bound does not assume eventual monotonicity.
-/
namespace Subsets
open Filter

theorem growth (f : ℕ → ℕ) (h : Rule f) (d : ℝ) :
    Tendsto (fun n : ℕ => (f n:ℝ)/(n:ℝ)^d) atTop atTop := by
  obtain ⟨k,hk⟩ := exists_nat_ge d
  apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_ge_atTop (16^(30000*(k+1)) : ℕ)]
    with n hn nb
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have q := Real.rpow_le_rpow_of_exponent_le p hk
  rw [Real.rpow_natCast] at q
  rw [rule_eq h n hn]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith : (0:ℝ) < n) d)).mpr
  apply le_trans (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg n))
  rw [mul_comm,←pow_succ]
  exact_mod_cast power k n nb

theorem answer : (∃ f, Rule f) ∧ ∀ f : ℕ → ℕ, Rule f →
    (∀ n, 8 ≤ n → n < f n) ∧
    (∀ n, 36 ≤ n → 11*f (n+1) ≤ 12*f n) ∧
    (∀ d : ℝ, 0 < d → Tendsto (fun n : ℕ => (f n:ℝ)/(n:ℝ)^d) atTop atTop) := by
  refine ⟨⟨a,a_rule⟩,?_⟩
  intro f h
  refine ⟨fun n hn => ?_,fun n hn => ?_,fun d _ => growth f h d⟩
  · rw [rule_eq h n (by omega)]
    exact above n hn
  · rw [rule_eq h (n+1) (by omega),rule_eq h n (by omega)]
    exact ratio n hn

#print axioms answer
#print axioms power
end Subsets
