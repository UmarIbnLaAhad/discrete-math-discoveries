module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section
open Finset Real

namespace Dense50

/-! Ordinary and triangular sums of second differences. -/

/-- Second differences starting at index one. Only positive batch
sizes occur in the applications. -/
def bend (b : ℕ → ℝ) (i : ℕ) : ℝ :=
  b (i+3) - 2*b (i+2) + b (i+1)

lemma sum_bend (b : ℕ → ℝ) (s : ℕ) :
    ∑ i ∈ range s, bend b i =
      b (s+2) - b (s+1) - (b 2 - b 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ, ih, bend]
    ring

lemma weight_total (s : ℕ) :
    ∑ i ∈ range s, ((s:ℝ)-i) = (s:ℝ) * (s+1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ]
    have e (i : ℕ) : (↑(s+1):ℝ) - i = ((s:ℝ)-i)+1 := by push_cast; ring
    simp_rw [e]
    rw [sum_add_distrib, ih, sum_const, card_range]
    simp only [nsmul_eq_mul]
    push_cast
    ring

lemma sum_weighted_bend (b : ℕ → ℝ) (s : ℕ) :
    ∑ i ∈ range s, ((s:ℝ)-i) * bend b i =
      b (s+2) - b 2 - s*(b 2-b 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ]
    have e (i : ℕ) : ((↑(s+1):ℝ)-i) * bend b i = ((s:ℝ)-i)*bend b i + bend b i := by
      push_cast
      ring
    simp_rw [e]
    rw [sum_add_distrib, ih, sum_bend, bend]
    push_cast
    ring

lemma weight_floor (N : ℕ) (hN : 2 ≤ N) :
    (N:ℝ)^2/2 ≤ ((2*N-2 : ℕ):ℝ) * (((2*N-2 : ℕ):ℝ)+1) / 2 := by
  rw [Nat.cast_sub (by omega : 2 ≤ 2*N)]
  push_cast
  have n : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  nlinarith [sq_nonneg ((N:ℝ)-2)]

/-- If each discrete second difference dominates a fixed quantity modulo
a uniform error, a single endpoint controls all the differences on the
triangular average. -/
lemma weighted_curvature (b : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) {gap ε : ℝ}
    (h₂ : 0 ≤ b 2) (h₁ : b 1 ≤ b 2) (hB : 0 ≤ b (2*N))
    (hc : ∀ i : ℕ, i < 2*N-2 → gap ≤ 2*bend b i + ε) :
    gap ≤ 4*b (2*N)/(N:ℝ)^2 + ε := by
  let s := 2*N-2
  let T := (s:ℝ) * (s+1)/2
  have hT : (N:ℝ)^2/2 ≤ T := weight_floor N hN
  have hNp : (0:ℝ) < N := by exact_mod_cast show 0 < N by omega
  have tp : 0 < T := lt_of_lt_of_le (by positivity) hT
  have e : s+2 = 2*N := by unfold s; omega
  have hs : T * (gap-ε) ≤ 2*b (2*N) := by
    calc
      T * (gap-ε) = ∑ i ∈ range s, ((s:ℝ)-i)*(gap-ε) := by
        rw [← sum_mul, weight_total]
      _ ≤ ∑ i ∈ range s, 2*(((s:ℝ)-i)*bend b i) := by
        refine sum_le_sum fun i hi => ?_
        have lt := mem_range.mp hi
        have pos : 0 ≤ (s:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast lt.le)
        have h := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (hc i lt)) pos
        linarith
      _ ≤ 2*b (2*N) := by
        rw [← mul_sum, sum_weighted_bend, e]
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (sub_nonneg.mpr h₁)]
  apply sub_le_iff_le_add.mp
  apply le_of_mul_le_mul_left _ tp
  refine hs.trans ?_
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hT hB]

end Dense50
