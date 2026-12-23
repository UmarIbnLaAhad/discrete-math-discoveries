module
public import Dense50.LowerModel
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Dense50.Lower

/-! Central binomial probabilities for an odd length, including length one. -/
@[simp] theorem tie_one : tie 1 = 1 := by
  norm_num [tie]

theorem tie_pos (n : ℕ) : 0 < tie n :=
  div_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self _ _)))
    (pow_pos (by norm_num) _)

private lemma tie_odd (r : ℕ) :
    tie (2*r+1) = (Nat.centralBinom r : ℝ) / 4^r := by
  rw [tie,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0 < (2:ℕ)),
    ← Nat.centralBinom_eq_two_mul_choose,pow_mul]
  norm_num

private lemma tie_step (r : ℕ) :
    (2*(r:ℝ)+2)*tie (2*(r+1)+1) = (2*(r:ℝ)+1)*tie (2*r+1) := by
  have h : ((r:ℝ)+1)*(Nat.centralBinom (r+1) : ℝ) =
      2*(2*(r:ℝ)+1)*(Nat.centralBinom r : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ r
  rw [tie_odd,tie_odd,pow_succ]
  field_simp
  linarith only [h]

private lemma tie_upper_aux (r : ℕ) :
    (2*(r:ℝ)+1)*tie (2*r+1)^2 ≤ 1 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (2*(r:ℝ)+2)^2 by positivity)
    calc
      _ = (2*(r:ℝ)+3)*((2*(r:ℝ)+2)*tie (2*(r+1)+1))^2 := by
        push_cast
        ring
      _ ≤ (2*(r:ℝ)+2)^2 * ((2*(r:ℝ)+1)*tie (2*r+1)^2) := by
        rw [tie_step]
        linarith only [mul_nonneg (show 0 ≤ 2*(r:ℝ)+1 by positivity)
          (sq_nonneg (tie (2*r+1)))]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (sq_nonneg _)

private lemma tie_lower_aux (r : ℕ) (hr : 1 ≤ r) :
    2 ≤ (7*(r:ℝ)+1)*tie (2*r+1)^2 := by
  induction r, hr using Nat.le_induction with
  | base => norm_num [tie,Nat.choose]
  | succ r _ ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (2*(r:ℝ)+2)^2 by positivity)
    calc
      _ ≤ (2*(r:ℝ)+2)^2 * ((7*(r:ℝ)+1)*tie (2*r+1)^2) :=
        mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ ≤ (7*(r:ℝ)+8)*((2*(r:ℝ)+2)*tie (2*(r+1)+1))^2 := by
        rw [tie_step]
        linarith only [mul_nonneg (show 0 ≤ 3*(r:ℝ)+4 by positivity)
          (sq_nonneg (tie (2*r+1)))]
      _ = _ := by push_cast; ring

/-- Squared singleton correlation of majority on an odd block. -/
theorem tie_bounds {b : ℕ} (hb : Odd b) :
    4/7 ≤ (b:ℝ) * tie b ^ 2 ∧ (b:ℝ) * tie b ^ 2 ≤ 1 := by
  obtain ⟨r,rfl⟩ := hb
  push_cast
  refine ⟨?_,tie_upper_aux r⟩
  by_cases hr : r = 0
  · subst r
    norm_num
  linarith only [tie_lower_aux r (Nat.one_le_iff_ne_zero.mpr hr),
    sq_nonneg (tie (2*r+1))]

#print axioms tie_bounds
end Dense50.Lower
