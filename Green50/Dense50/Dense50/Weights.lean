module
public import Dense50.ExactPeriods
public import Dense50.Permute
import Mathlib.Tactic.FieldSimp
/-! Inverse-deficiency weights and the marked event in the mixture. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family

theorem all_powers (q : AllInput) :
    ∃ A : ℝ, 0 < A ∧ ∀ l : ℝ, 0 < l → ∀ j : ℕ, UniformSteps l (A*l) j := by
  obtain ⟨D,hD,k⟩ := exact_contraction
  have pd : 0 < D := zero_lt_one.trans_le hD
  refine ⟨16*D,by positivity,?_⟩
  intro l pl j
  rcases le_total (16*D*l) 1 with low|high
  · refine steps q (by positivity) low pl pd (le_refl (1:ℝ))
      (fun t ht => by rw [rpow_one]; exact k t ht) j ?_
    intro i _
    rw [rpow_one,pow_succ]
    exact le_of_eq (by ring)
  · intro E _ _ _ _ S P hp _
    refine le_trans ?_ (le_mul_of_one_le_left (h_nonneg hp) (one_le_pow₀ high))
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (h_sum_left S (foldLaw P j) P).trans ih

variable {I : Type} [Fintype I] [DecidableEq I] {S : Finset I} {j : ℕ}

lemma factorial_control (j : ℕ) (hj : 1 ≤ j) :
    8*((j:ℝ)+1)^(j+1) ≤ (8*exp 2)^j*((j+1).factorial:ℝ) := by
  have n : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have e := Real.pow_div_factorial_le_exp ((j:ℝ)+1) (by positivity : 0 ≤ (j:ℝ)+1) (j+1)
  have g := (div_le_iff₀ (by positivity)).mp e
  have f : exp ((j:ℝ)+1) ≤ (exp 2)^j := by
    rw [← Real.exp_nat_mul]
    exact exp_le_exp.mpr (by linarith)
  have h : (8:ℝ) ≤ 8^j := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) hj
  rw [mul_pow,mul_assoc]
  exact mul_le_mul h (g.trans (mul_le_mul_of_nonneg_right f (by positivity))) (by positivity) (by norm_num)

omit [DecidableEq G] in
lemma select_weights (a : I → Point G) (hz : ∀ i ∈ S, 0 < bits (a i))
    (hj : 1 ≤ j) (hs : S.card = j+1) :
    ∃ p : I → ℝ, ∃ hp : Law p, 0 < h ⊤ (familyOn a hp) ∧
      0 < (S.card.factorial:ℝ)*(∏ i ∈ S, p i) ∧
      8*(h ⊤ (familyOn a hp))^(j+1) ≤
        (8*exp 2)^j * ((S.card.factorial:ℝ)*(∏ i ∈ S, p i)) *
          (∏ i ∈ S, bits (a i)) := by
  let z := ∑ i ∈ S, (bits (a i))⁻¹
  have pz : 0 < z := sum_pos (fun i hi => inv_pos.mpr (hz i hi))
    (card_pos.mp (by omega))
  let p (i : I) := if i ∈ S then (bits (a i))⁻¹/z else 0
  have eq (i) (hi : i ∈ S) : p i = (bits (a i))⁻¹/z := ite_eq_left hi
  have hp : Law p := by
    constructor
    · intro i
      unfold p
      split
      next hi => exact (div_pos (inv_pos.mpr (hz i hi)) pz).le
      · exact le_rfl
    · rw [← sum_subset (subset_univ S) (fun i _ hi => show p i = 0 from ite_eq_right hi)]
      rw [sum_congr rfl eq,← sum_div]
      exact div_self pz.ne'
  have ht : h ⊤ (familyOn a hp) = (S.card:ℝ) * (1/z) * log 2 := by
    rw [h,avg_on,←sum_subset (subset_univ S) (fun i _ hi =>
      show p i*loss ⊤ (a i) = 0 by simp [p,hi])]
    have f (i) (hi : i ∈ S) : p i*loss ⊤ (a i) = (1/z)*log 2 := by
      rw [eq i hi,bits_loss]
      have w := hz i hi
      field_simp
    rw [sum_congr rfl f,sum_const,nsmul_eq_mul,mul_assoc]
  have g : (∏ i ∈ S, p i) * (∏ i ∈ S, bits (a i)) = (1/z)^S.card := by
    rw [←prod_mul_distrib]
    have f (i) (hi : i ∈ S) : p i * bits (a i) = 1/z := by
      rw [eq i hi]
      have w := hz i hi
      field_simp
    rw [prod_congr rfl f,prod_const]
  have pp : 0 < ∏ i ∈ S, p i :=
    prod_pos fun i hi => by rw [eq i hi]; exact div_pos (inv_pos.mpr (hz i hi)) pz
  have l := pos_two
  have c : 0 < (S.card:ℝ) := by rw [hs]; positivity
  refine ⟨p,hp,by rw [ht]; positivity,by positivity,?_⟩
  rw [ht,mul_assoc _ _ (∏ i ∈ S, bits (a i)),mul_assoc _ _ (∏ i ∈ S, bits (a i)),g,hs]
  have t : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have n : (log 2)^(j+1) ≤ 1 := pow_le_one₀ l.le t
  have v := factorial_control j hj
  rw [Nat.cast_add,Nat.cast_one,mul_pow,mul_pow]
  have k : 0 ≤ 1/z := by positivity
  calc
    _ ≤ 8*(((j:ℝ)+1)^(j+1)*(1/z)^(j+1)) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) n) (by norm_num)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right v (pow_nonneg k (j+1))]

#print axioms select_weights
end Dense50
