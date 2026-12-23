module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The clipped statistic for independent signs, given by finite sums. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Dense50.Lower
variable {I : Type} [Fintype I]

def signBit (b : Bool) : ℝ := if b then 1 else -1

def signProb (z : ℝ) (b : Bool) : ℝ := (1 + signBit b * z) / 2

def clipped (M r s : ℝ) : ℝ := min 1 (max 0 ((s - (M - 32*r)) / (40*r)))

def ramp (z : I → ℝ) (M : ℝ) : ℝ :=
  ∑ s : I → Bool, (∏ i, signProb (z i) (s i)) *
    clipped M (Real.sqrt (Fintype.card I)) (∑ i, signBit (s i))

lemma clipped_mem (M r s : ℝ) : 0 ≤ clipped M r s ∧ clipped M r s ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma signProb_nonneg {x : ℝ} (hx : |x| ≤ 1) (b : Bool) : 0 ≤ signProb x b := by
  obtain ⟨hn,hp⟩ := abs_le.mp hx
  cases b <;> simp only [signProb,signBit, Bool.false_eq_true, ite_false, ite_true] <;> linarith

lemma signProb_sum (x : ℝ) : ∑ b : Bool, signProb x b = 1 := by
  rw [Fintype.sum_bool]
  simp [signProb,signBit]
  ring

lemma signProb_prod_sum (z : I → ℝ) :
    (∑ s : I → Bool, ∏ i, signProb (z i) (s i)) = 1 := by
  rw [← Fintype.prod_sum (fun i b ↦ signProb (z i) b)]
  simp only [signProb_sum, prod_const_one]

theorem ramp_mem (z : I → ℝ) (M : ℝ) (h : ∀ i, |z i| ≤ 1) :
    0 ≤ ramp z M ∧ ramp z M ≤ 1 := by
  have hp (s : I → Bool) : 0 ≤ ∏ i, signProb (z i) (s i) :=
    Finset.prod_nonneg fun i _ ↦ signProb_nonneg (h i) _
  constructor
  · exact sum_nonneg fun s _ ↦ mul_nonneg (hp s) (clipped_mem _ _ _).1
  · refine le_trans ?_ (signProb_prod_sum z).le
    exact sum_le_sum fun s _ ↦ mul_le_of_le_one_right (hp s) (clipped_mem _ _ _).2

end Dense50.Lower
