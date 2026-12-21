import Spider.Tail
import Spider.Symmetry
import Spider.Transform
import Mathlib.Algebra.BigOperators.Intervals

namespace Spider
open Finset
open scoped Classical
noncomputable section

def hit (r m : ℕ) : ℚ := if m = 0 then 0 else coin m r
def gain (r m : ℕ) : ℚ := hit r m - penalty * prize m

@[simp] lemma hit_zero (r : ℕ) : hit r 0 = 0 := by simp [hit]
@[simp] lemma hit_succ (r m : ℕ) : hit r (m+1) = coin (m+1) r := by simp [hit]

lemma gain_zero (r : ℕ) : gain r 0 = 0 := by simp [gain,prize]

lemma gain_bound (r m : ℕ) : gain r m ≤ 1 := by
  cases m with
  | zero => rw [gain_zero];decide
  | succ m =>
    simp only [gain,hit_succ,prize,Nat.succ_ne_zero,ite_false,mul_one]
    exact (sub_le_self _ (by unfold penalty;norm_num)).trans (coin_le _ _)

lemma reflected (m r : ℕ) : ∑ j ∈ range m, coin (m-j) r ≤ 2 := by
  have e := sum_range_reflect (fun j => coin (j+1) r) m
  have h := column_shift m r
  rw [←e] at h
  convert h using 1
  exact sum_congr rfl fun i hi => by
    have := mem_range.mp hi
    congr 1
    omega

lemma near_payoff (r t : ℕ) (lo : (K-1)*L ≤ t) (hi : t ≤ threshold) :
    ∑ j ∈ range L, nb K t j * gain r (L-j) ≤ eps := by
  have point (j) (hj : j ∈ range L) :
      nb K t j * gain r (L-j) ≤ nb K t J * coin (L-j) r - penalty * nb K t j := by
    have lt := mem_range.mp hj
    have nz : L-j ≠ 0 := by omega
    unfold gain hit prize
    rw [ite_eq_right nz,ite_eq_right nz,mul_one,mul_sub,mul_comm _ penalty]
    exact sub_le_sub (mul_le_mul_of_nonneg_right (nb_mono K2 lo Lpos lt) (coin_nn _ _)) le_rfl
  have h := sum_le_sum point
  rw [sum_sub_distrib,←mul_sum,←mul_sum] at h
  refine h.trans ?_
  have u := mul_le_mul_of_nonneg_left (reflected L r) (nb_nn K2 t J)
  have b := near_peak lo hi
  change nb K t J * (∑ x ∈ range L, coin (L-x) r) -
    16/100000000 * (∑ x ∈ range L, nb K t x) ≤ (1:ℚ)/1000000000000000
  have arithmetic (x y z : ℚ) (a : x*z ≤ x*2) (b : 12500000*x ≤ y) :
      x*z-16/100000000*y ≤ 1/1000000000000000 := by linarith
  exact arithmetic _ _ _ u b

lemma hit_bound (i : Fin K) (r : ℕ) :
    race (full K L) i (hit r) ≤ (17:ℚ)/1000000000000000 := by
  have e := extend_bound K2 Lpos (gain_zero r) (gain_bound r)
    (near_payoff r) (fun _ t => far_bound t) (full K L) i 0 rfl (by simp [mass,full])
  rw [smooth_zero _ _ _ Lpos, show put (full K L) i L = full K L from put_back _ _] at e
  unfold gain at e
  rw [race_linear] at e
  have win := prize_uniform K L i Lpos
  change (10000000:ℚ) * race (full K L) i prize = 1 at win
  unfold penalty eps at e
  linarith only [win,e]

end
end Spider
