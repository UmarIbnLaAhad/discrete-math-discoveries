import Subsets.Branch

namespace Subsets
open Finset

variable {i m n q : ℕ}

lemma width_mono : Monotone width := by
  apply monotone_nat_of_le_succ
  intro m
  rw [width_succ];omega

/-- If 300m ≤ q^3, no weight with index greater than q contributes to a sum ≤ m. -/
lemma small_count (hq : 36 ≤ q) (cut : 300*m ≤ q^3) (hi : i ≤ m) (s : ℕ) :
    row s i ≤ 2^q := by
  induction s with
  | zero =>
    have := Nat.lt_two_pow_self (n := q)
    simp only [row]; split <;> omega
  | succ s ih =>
    by_cases h : s < q
    · exact (row_count _ _).trans (Nat.pow_le_pow_right (by decide) h)
    have big := cube_growth (s+1) (by omega)
    have higher : q^3 < (s+1)^3 := Nat.pow_lt_pow_left (by omega) (by decide)
    rw [row_succ,addWeight,shift,ite_eq_right (by omega),add_zero]
    exact ih

lemma cube_exp (hq : 10 ≤ q) : q^3 ≤ 2^q := by
  induction q,hq using Nat.le_induction with
  | base => decide
  | succ q h ih =>
    rw [pow_succ 2 q]
    have step : 10*(q+1) ≤ 11*q := by omega
    have p := Nat.pow_le_pow_left step 3
    rw [mul_pow,mul_pow] at p
    omega

lemma short_width (hq : 36 ≤ q) (cut : 300*m ≤ q^3) : width m ≤ 16^q := by
  have cap : ∀ j ∈ range m, a (j+1) ≤ 2^q := by
    intro j hj
    have le := mem_range.mp hj
    by_cases early : j+1 ≤ 3
    · rw [a,ite_eq_left early]
      have := Nat.lt_two_pow_self (n := q)
      omega
    rw [late _ (by omega)]
    exact small_count hq cut le _
  have w := sum_le_sum cap
  rw [sum_const,card_range,Nat.nsmul_eq_mul] at w
  have t := cube_exp (q := q) (by omega)
  refine le_trans w (le_trans (Nat.mul_le_mul_right (2^q) (show m ≤ 2^q by omega)) ?_)
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

lemma first_cross {H : ℕ} (hn : 37 ≤ n) (hh : 36 ≤ H) (before : width H ≤ n) :
    ∃ m, H < m ∧ m ≤ n-1 ∧ Middle m n ∧ width m ≤ 3*n := by
  have endPoint : 2*n ≤ width (n-1) := by
    have a := invariant (n-1) (by omega)
    have := a.sum;have := a.big
    omega
  have ex : ∃ m, 2*n ≤ width m := ⟨n-1,endPoint⟩
  let m := Nat.find ex
  have lb : 2*n ≤ width m := Nat.find_spec ex
  have high : H < m := by
    by_contra! l
    have := width_mono l
    omega
  have prev : ¬2*n ≤ width (m-1) := Nat.find_min ex (show m-1 < m by omega)
  have step := (step_bound (m := m-1) (by omega)).1
  have eq := width_succ (m-1)
  rw [Nat.sub_add_cancel (by omega)] at step eq
  exact ⟨m,high,Nat.find_min' ex endPoint,by unfold Middle;omega,by omega⟩

/-- Explicit (deliberately loose) thresholds, independent of any monotonicity conjecture. -/
theorem power_at_scale (d : ℕ) (hq : 30000*(d+1) ≤ q)
    (lo : 16^q ≤ n) (hi : n < 16^(q+1)) : n^(d+1) ≤ a n := by
  let H := 100*(d+1)*q^2
  have cut : 300*H ≤ q^3 := by
    unfold H
    nlinarith only [Nat.mul_le_mul_right (q^2) hq]
  have pos : 36 ≤ q := by omega
  have hin : 36 ≤ H := by
    unfold H
    have := Nat.pow_pos (n := 2) (show 0 < q by omega)
    nlinarith
  have hn : 37 ≤ n := by
    have h : 16^2 ≤ 16^q := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨m,hm,mt,c,w⟩ := first_cross hn hin ((short_width pos cut).trans lo)
  have size : width m+1 ≤ 2^(5*q) := by
    have u : 4*16^(q+1) ≤ 2^(5*q) := by
      rw [show (16:ℕ) = 2^4 by decide,← pow_mul,show (4:ℕ)*2^(4*(q+1)) =
        2^(2+4*(q+1)) by rw [pow_add];rfl]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have steps : 36+(10*q+1)*(5*q*(d+1)) ≤ H := by
    unfold H
    have k := Nat.mul_le_mul_right (d+1) (show 36 + (10*q+1)*(5*q) ≤ 100*q^2 by
      nlinarith)
    nlinarith
  have growth := many_log q m n (5*q*(d+1)) (by omega) size c
  have top : n ≤ 2^(5*q) := by unfold Middle at c;omega
  rw [late n (by omega)]
  refine (Nat.pow_le_pow_left top (d+1)).trans ?_
  rw [←pow_mul]
  exact growth.trans (row_mono mt)

theorem power (d n : ℕ) (hn : 16^(30000*(d+1)) ≤ n) : n^(d+1) ≤ a n := by
  have q := Nat.le_log_of_pow_le (by decide : 1 < 16) hn
  have pn : n ≠ 0 := by
    have : 0 < 16^(30000*(d+1)) := Nat.pow_pos (by decide)
    omega
  exact power_at_scale d q (Nat.pow_log_le_self 16 pn)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 16) n)

end Subsets
