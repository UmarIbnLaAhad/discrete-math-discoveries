import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Convert

namespace Spider
open Finset
open scoped Classical
noncomputable section

/-- The survivor on a path of m edges, numbered 0 through m. -/
def coin (m r : ℕ) : ℚ := m.choose r / (2:ℚ)^m

lemma coin_nn (m r : ℕ) : 0 ≤ coin m r := by unfold coin; positivity

lemma coin_le (m r : ℕ) : coin m r ≤ 1 := by
  rw [coin,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast Nat.choose_le_two_pow m r

@[simp] lemma coin_initial (r : ℕ) : coin 0 r = if r = 0 then 1 else 0 := by
  cases r <;> simp [coin]

lemma coin_succ (m r : ℕ) :
    2*coin (m+1) (r+1) = coin m r + coin m (r+1) := by
  unfold coin
  rw [Nat.choose_succ_succ',pow_succ]
  push_cast
  field_simp

lemma coin_zero (m : ℕ) : 2*coin (m+1) 0 = coin m 0 := by
  simp only [coin,Nat.choose_zero_right,Nat.cast_one,pow_succ]
  field_simp

lemma column (m r : ℕ) : ∑ j ∈ range m, coin j r ≤ 2 := by
  induction r with
  | zero =>
    have eq : ∑ j ∈ range m, coin j 0 = 2 - 2*coin m 0 := by
      induction m with
      | zero => norm_num
      | succ m ih => rw [sum_range_succ,ih]; linarith [coin_zero m]
    rw [eq]
    linarith [coin_nn m 0]
  | succ r ih =>
    have u : 2 * ∑ j ∈ range m, coin (j+1) (r+1) =
        (∑ j ∈ range m, coin j r) + ∑ j ∈ range m, coin j (r+1) := by
      rw [mul_sum,←sum_add_distrib]
      exact sum_congr rfl (fun j _ => coin_succ j r)
    have v := sum_range_succ' (fun j => coin j (r+1)) m
    rw [sum_range_succ] at v
    simp only [coin_initial, Nat.succ_ne_zero, ite_false,add_zero] at v
    linarith [coin_nn m (r+1)]

lemma column_shift (m r : ℕ) : ∑ j ∈ range m, coin (j+1) r ≤ 2 := by
  have h := column (m+1) r
  rw [sum_range_succ'] at h
  linarith [coin_nn 0 r]

def central (n : ℕ) : ℚ := (Nat.centralBinom n : ℚ) / (4:ℚ)^n

lemma sum_squares (n : ℕ) : ∑ j ∈ range (n+1), (coin n j)^2 = central n := by
  simp only [coin,div_pow,central,Nat.centralBinom]
  simp only [div_eq_mul_inv,←sum_mul]
  rw [show ((2:ℚ)^n)^2 = 4^n by rw [←pow_mul, Nat.mul_comm, pow_mul];norm_num]
  congr 1
  exact_mod_cast Nat.sum_range_choose_sq n

lemma central_step (n : ℕ) :
    (2*(n:ℚ)+2) * central (n+1) = (2*(n:ℚ)+1) * central n := by
  have h : ((n:ℚ)+1)*(Nat.centralBinom (n+1) : ℚ) =
      2*(2*(n:ℚ)+1)*(Nat.centralBinom n : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold central
  rw [pow_succ]
  field_simp
  linarith

lemma central_lower (n : ℕ) (hn : 1 ≤ n) : 1 ≤ 4*(n:ℚ)*(central n)^2 := by
  induction n,hn using Nat.le_induction with
  | base => norm_num [central,Nat.centralBinom,Nat.choose]
  | succ n hn ih =>
    push_cast
    have eq := congrArg (fun x : ℚ => x^2) (central_step n)
    have hp : 0 < (n:ℚ)+1 := by positivity
    apply le_of_mul_le_mul_left _ hp
    linarith only [eq,ih,mul_le_mul_of_nonneg_left ih (show (0:ℚ) ≤ n by positivity),
      sq_nonneg (central n)]

end
end Spider
