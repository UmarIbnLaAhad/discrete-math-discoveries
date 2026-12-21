import Spider.Binomial
import Mathlib.Tactic.LinearCombination

namespace Spider
open Finset
open scoped Classical
noncomputable section

/-- Number of draws of one fixed label before t other labels are drawn. -/
def nb (k t j : ℕ) : ℚ :=
  ((t+j-1).choose j : ℚ) * ((k:ℚ)-1)^t / (k:ℚ)^(t+j)

variable {k t j L : ℕ}

lemma k_pos (hk : 2 ≤ k) : 0 < (k:ℚ) := by exact_mod_cast (show 0 < k by omega)
lemma k_big (hk : 2 ≤ k) : 0 < (k:ℚ)-1 := by
  have : (2:ℚ) ≤ k := by exact_mod_cast hk
  linarith

lemma nb_nn (hk : 2 ≤ k) (t j : ℕ) : 0 ≤ nb k t j := by
  have := k_big hk
  unfold nb
  positivity

@[simp] lemma nb_initial (k j : ℕ) : nb k 0 j = if j = 0 then 1 else 0 := by
  cases j <;> simp [nb]

lemma nb_zero (hk : 2 ≤ k) (t : ℕ) :
    (k:ℚ)*nb k (t+1) 0 = ((k:ℚ)-1)*nb k t 0 := by
  have := k_pos hk
  simp only [nb,Nat.choose_zero_right,Nat.add_zero,Nat.cast_one,pow_succ]
  field_simp

lemma nb_step (hk : 2 ≤ k) (t j : ℕ) :
    (k:ℚ)*nb k (t+1) (j+1) = ((k:ℚ)-1)*nb k t (j+1) + nb k (t+1) j := by
  have := k_pos hk
  unfold nb
  rw [show t+1+(j+1)-1=t+j+1 by omega,show t+(j+1)-1=t+j by omega,
    show t+1+j-1=t+j by omega,Nat.choose_succ_succ',
    show t+1+(j+1) = t+j+1+1 by omega, show t+(j+1)=t+j+1 by omega,
    show t+1+j=t+j+1 by omega,pow_succ _ (t+j+1),pow_succ _ t]
  push_cast
  field_simp
  ring

lemma nb_ratio (hk : 2 ≤ k) (ht : 1 ≤ t) (j : ℕ) :
    (k:ℚ)*((j:ℚ)+1)*nb k t (j+1) = ((t:ℚ)+j)*nb k t j := by
  have := k_pos hk
  have eq : ((t:ℚ)+j)*((t+j-1).choose j:ℚ) =
      ((t+j).choose (j+1):ℚ) * ((j:ℚ)+1) := by
    have e := Nat.add_one_mul_choose_eq (t+j-1) j
    rw [Nat.sub_add_cancel (by omega)] at e
    exact_mod_cast e
  unfold nb
  rw [show t+(j+1)-1=t+j by omega,show t+(j+1)=t+j+1 by omega,pow_succ]
  field_simp
  linear_combination -((k:ℚ)-1)^t * eq

/-- A finite telescoping identity with an explicit last term. -/
lemma nb_balance (hk : 2 ≤ k) (t m : ℕ) (f : ℕ → ℚ) :
    (∑ j ∈ range (m+1), nb k (t+1) j * ((k:ℚ)*f j - f (j+1))) +
      nb k (t+1) m * f (m+1) =
    ((k:ℚ)-1) * ∑ j ∈ range (m+1), nb k t j*f j := by
  induction m with
  | zero =>
    rw [zero_add,sum_range_one,sum_range_one]
    linear_combination f 0 * nb_zero hk t
  | succ m ih =>
    rw [sum_range_succ _ (m+1), sum_range_succ (fun j => nb k t j * f j)]
    linear_combination ih + f (m+1) * nb_step hk t m

lemma nb_sum (hk : 2 ≤ k) (t n : ℕ) : ∑ j ∈ range n, nb k t j ≤ 1 := by
  induction t with
  | zero =>
    cases n with
    | zero => simp
    | succ n => simp
  | succ t ih =>
    cases n with
    | zero => simp
    | succ m =>
      have h := nb_balance hk t m (fun _ => 1)
      simp only [mul_one,←sum_mul] at h
      have u := mul_le_mul_of_nonneg_left ih (k_big hk).le
      apply le_of_mul_le_mul_left _ (k_big hk)
      linarith only [h,u,nb_nn hk (t+1) m]

lemma nb_one (hk : 2 ≤ k) (t j : ℕ) : nb k t j ≤ 1 := by
  exact (single_le_sum (s := range (j+1)) (f := nb k t)
    (fun i _ => nb_nn hk t i) (mem_range.mpr (Nat.lt_succ_self j))).trans (nb_sum hk t _)

lemma nb_mono (hk : 2 ≤ k) (ht : (k-1)*L ≤ t) (hl : 1 ≤ L) (hj : j < L) :
    nb k t j ≤ nb k t (L-1) := by
  have hp : 1 ≤ t := by
    have := Nat.mul_le_mul (show 1 ≤ k-1 by omega) hl
    omega
  suffices mono : ∀ i : ℕ, i+1 < L → nb k t i ≤ nb k t (i+1) by
    exact monotoneOn_of_le_succ (s := Set.Iic (L-1)) (f := nb k t)
      (by infer_instance) (fun i _ _ h => mono i (by change i+1 ≤ L-1 at h; omega))
      (show j ∈ Set.Iic (L-1) from by simp; omega) (show L-1 ∈ Set.Iic (L-1) by simp)
      (by omega)
  intro i hi
  have mul := Nat.mul_le_mul_left (k-1) (show i+2 ≤ L by omega)
  have cmp : (k:ℚ)*((i:ℚ)+1) ≤ (t:ℚ)+i := by
    have t1 : k*(i+1) ≤ t+i := by
      have e : (k-1)+1=k := by omega
      nlinarith [mul.trans ht,congrArg (fun z => z*i) e]
    exact_mod_cast t1
  have kp := k_pos hk
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℚ)*((i:ℚ)+1) by positivity)
  rw [nb_ratio hk hp]
  exact mul_le_mul_of_nonneg_right cmp (nb_nn hk t i)

end
end Spider
