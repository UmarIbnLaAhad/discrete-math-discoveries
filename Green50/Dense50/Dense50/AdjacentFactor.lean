module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! An explicit contraction margin for the adjacent-scale inequality.
Taking δ = u / 100 gives a margin of at least u / 32 throughout
0 < u < 1/2. No differentiability estimate is required. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section
namespace Dense50

def adjacentFactor (u δ : ℝ) : ℝ :=
    (1+2*δ)/3 * (2:ℝ)^(1-u) + 2*(1-δ)/3 * (1/2:ℝ)^(1-u)

private lemma adj_two_lower {u : ℝ} (hu : 0 < u) :
    1 + u/2 ≤ (2:ℝ)^u := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  have l : 1/2 ≤ Real.log 2 := by linarith
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  exact le_trans (by linarith [mul_le_mul_of_nonneg_right l hu.le])
    (Real.add_one_le_exp _)

private lemma adj_two_upper {u : ℝ} (hu' : u < 1/2) :
    (2:ℝ)^u ≤ 3/2 := by
  have h : ((2:ℝ)^u)^2 ≤ 2 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show u*(↑(2:ℕ) : ℝ) ≤ 1 by push_cast; linarith)).trans_eq (Real.rpow_one _)
  nlinarith [sq_nonneg ((2:ℝ)^u - 3/2)]

theorem adjacent_contraction {u : ℝ} (hu : 0 < u) (hu' : u < 1/2) :
    adjacentFactor u (u/100) ≤ 1 - u/32 := by
  let z := (2:ℝ)^u
  have hz : 0 < z := by unfold z; positivity
  have lo : 1 + u/2 ≤ z := adj_two_lower hu
  have hi : z ≤ 3/2 := adj_two_upper hu'
  have a : u/4 ≤ (z-1)*(2-z) := by
    have e := mul_le_mul (show u/2 ≤ z-1 by linarith)
      (show 1/2 ≤ 2-z by linarith) (by norm_num) (by linarith)
    linarith
  have b : u*z ≤ u*(3/2) := mul_le_mul_of_nonneg_left hi hu.le
  have c : (2:ℝ)^(1-u) = 2/z := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one]
  have d : (1/2:ℝ)^(1-u) = z/2 := by
    rw [Real.div_rpow (by norm_num) (by norm_num),Real.one_rpow,c]
    field_simp
  unfold adjacentFactor
  rw [c,d]
  apply le_of_mul_le_mul_left _ hz
  field_simp
  nlinarith only [a,b,hu,mul_nonneg hu.le (sq_nonneg z)]

end Dense50
