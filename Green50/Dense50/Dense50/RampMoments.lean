module
public import Dense50.RampBase

/-! Finite conditioning and the variance estimate for the clipped sign statistic. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Dense50.Lower
variable {I : Type} [Fintype I]

namespace Ramp

def total (s : I → Bool) : ℝ := ∑ i, signBit (s i)

def avg (z : I → ℝ) (f : (I → Bool) → ℝ) : ℝ :=
  ∑ s : I → Bool, (∏ i, signProb (z i) (s i)) * f s

lemma avg_const (z : I → ℝ) (a : ℝ) : avg z (fun _ ↦ a) = a := by
  rw [avg, ← sum_mul, signProb_prod_sum, one_mul]

lemma avg_sub (z : I → ℝ) (f g : (I → Bool) → ℝ) :
    avg z (fun s ↦ f s - g s) = avg z f - avg z g := by
  simp only [avg, mul_sub, sum_sub_distrib]

lemma avg_mul (z : I → ℝ) (a : ℝ) (f : (I → Bool) → ℝ) :
    avg z (fun s ↦ a * f s) = a * avg z f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun s _ ↦ mul_left_comm _ _ _

lemma avg_mono {z : I → ℝ} (hz : ∀ i, |z i| ≤ 1) {f g : (I → Bool) → ℝ}
    (h : ∀ s, f s ≤ g s) : avg z f ≤ avg z g :=
  sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (h s)
    (prod_nonneg fun i _ ↦ signProb_nonneg (hz i) _)

lemma avg_congr (z : I → ℝ) {f g : (I → Bool) → ℝ}
    (h : ∀ s, f s = g s) : avg z f = avg z g := congrArg (avg z) (funext h)

private def trade (i : I) (v : (I → Bool) × Bool) : (I → Bool) × Bool :=
  (Function.update v.1 i v.2, v.1 i)

omit [Fintype I] in
private lemma trade_inv (i : I) : Function.Involutive (trade i) := by
  rintro ⟨s,b⟩
  simp [trade, Function.update_idem]

private lemma trade_prob (z w : I → ℝ) (i : I) (h : ∀ j, j ≠ i → z j = w j)
    (s : I → Bool) (b : Bool) :
    (∏ j, signProb (z j) (Function.update s i b j)) * signProb (w i) (s i) =
    (∏ j, signProb (w j) (s j)) * signProb (z i) b := by
  rw [← Finset.mul_prod_erase _ _ (mem_univ i),
      ← Finset.mul_prod_erase univ (fun j ↦ signProb (w j) (s j)) (mem_univ i)]
  have he : (∏ j ∈ univ.erase i, signProb (z j) (Function.update s i b j)) =
      ∏ j ∈ univ.erase i, signProb (w j) (s j) := by
    refine prod_congr rfl fun j hj ↦ ?_
    have hji := (Finset.mem_erase.mp hj).1
    rw [Function.update_of_ne hji,h j hji]
  rw [Function.update_self, he]
  ring

/-- Trade the i-th sign for an independent extra sign with the desired bias. -/
lemma avg_condition (z w : I → ℝ) (i : I) (h : ∀ j, j ≠ i → z j = w j)
    (f : (I → Bool) → ℝ) :
    avg z f = avg w (fun s ↦ signProb (z i) true * f (Function.update s i true) +
      signProb (z i) false * f (Function.update s i false)) := by
  let F (v : (I → Bool) × Bool) :=
    ((∏ j, signProb (z j) (v.1 j)) * signProb (w i) v.2) * f v.1
  calc
    avg z f = ∑ v, F v := by
      rw [Fintype.sum_prod_type]
      unfold avg
      apply sum_congr rfl
      intro s _
      dsimp only [F]
      rw [← sum_mul,← mul_sum,signProb_sum,mul_one]
    _ = ∑ v, F (trade i v) :=
      (Equiv.sum_comp ((trade_inv i).toPerm (trade i)) F).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold avg
      refine sum_congr rfl fun s _ ↦ ?_
      dsimp only [F,trade]
      simp only [trade_prob z w i h, Fintype.sum_bool]
      ring

lemma total_update (i : I) (s : I → Bool) (b : Bool) :
    total (Function.update s i b) = total s - signBit (s i) + signBit b := by
  have hh : (∑ j ∈ univ.erase i, signBit (Function.update s i b j)) =
      ∑ j ∈ univ.erase i, signBit (s j) := by
    refine sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  unfold total
  rw [← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add univ (fun j ↦ signBit (s j)) (mem_univ i)]
  rw [hh,Function.update_self]
  ring

private lemma covariance (z : I → ℝ) (i : I) :
    avg z (fun s ↦ (signBit (s i) - z i) * (total s - ∑ j, z j)) = 1 - z i ^ 2 := by
  rw [avg_condition z z i (fun _ _ ↦ rfl)]
  refine (avg_congr z (g := fun _ ↦ 1 - z i ^ 2) ?_).trans (avg_const _ _)
  intro s
  simp only [Function.update_self,total_update, signProb, signBit, Bool.false_eq_true,
    ite_true, ite_false]
  ring

lemma variance (z : I → ℝ) :
    avg z (fun s ↦ (total s - ∑ j, z j)^2) ≤ (Fintype.card I : ℝ) := by
  calc
    _ = avg z (fun s ↦ ∑ i, (signBit (s i) - z i) * (total s - ∑ j, z j)) := by
      refine avg_congr z fun s ↦ ?_
      rw [← sum_mul,sum_sub_distrib, pow_two]
      rfl
    _ = ∑ i, avg z (fun s ↦ (signBit (s i) - z i) * (total s - ∑ j, z j)) := by
      simp only [avg,mul_sum]
      rw [sum_comm]
    _ = ∑ i, (1 - z i ^ 2) := sum_congr rfl fun i _ ↦ covariance z i
    _ ≤ ∑ _ : I, (1 : ℝ) := sum_le_sum fun i _ ↦ sub_le_self _ (sq_nonneg _)
    _ = _ := by simp

end Ramp
end Dense50.Lower
