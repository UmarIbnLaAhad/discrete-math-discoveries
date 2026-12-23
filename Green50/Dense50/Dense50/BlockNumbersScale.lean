module
public import Dense50.LowerModel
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


/-! Ternary scales for primary blocks and their subdivisions. -/

/-- At scale `j`, a subblock of length `3^k` incurs deficiency
`d * (3^j / 3^k)`. The least admissible exponent depends only on `D`,
so equal deficiency budgets receive the same subdivision. -/
lemma subblock_exists (d j D : ℕ) :
    ∃ k : ℕ, d * 3^j ≤ max d D * 3^k :=
  ⟨j, Nat.mul_le_mul_right _ (le_max_left _ _)⟩

def subblockLength (d j D : ℕ) : ℕ := 3^(Nat.find (subblock_exists d j D))

lemma subblockLength_spec {d j D : ℕ} (hd : 1 ≤ d) (hD : d ≤ D) :
    Odd (subblockLength d j D) ∧ subblockLength d j D ∣ 3^j ∧
    d * (3^j / subblockLength d j D) ≤ D ∧
    (D = d → subblockLength d j D = 3^j) ∧
    (subblockLength d j D ≠ 1 → D * subblockLength d j D ≤ 3*(d * 3^j)) := by
  let e := subblock_exists d j D
  let k := Nat.find e
  have hk : k ≤ j := Nat.find_min' e (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hdiv : 3^k ∣ (3:ℕ)^j := pow_dvd_pow _ hk
  have hs : d*3^j ≤ D*3^k := by
    rw [← max_eq_right hD]
    exact Nat.find_spec e
  unfold subblockLength
  refine ⟨(show Odd (3:ℕ) from ⟨1,rfl⟩).pow,hdiv,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < (3:ℕ)^k by positivity)
    change d * (3^j / 3^k) * 3^k ≤ _
    rw [Nat.mul_assoc,Nat.div_mul_cancel hdiv]
    exact hs
  · intro he
    rw [he] at hs
    exact (Nat.le_of_dvd (by positivity) hdiv).antisymm (Nat.le_of_mul_le_mul_left hs hd)
  · intro hn
    have hp : 0 < k := by
      by_contra! h
      exact hn (show (3:ℕ)^k = 1 by rw [Nat.eq_zero_of_le_zero h,pow_zero])
    have hprev : D * 3^(k-1) < d * 3^j := by
      have a := Nat.find_min e (show k - 1 < k by omega)
      change ¬ d * 3^j ≤ max d D * 3^(k-1) at a
      rw [max_eq_right hD] at a
      exact lt_of_not_ge a
    change D * 3^k ≤ _
    calc
      _ = 3*(D*3^(k-1)) := by
        conv_lhs => rw [show k = k-1+1 by omega,pow_succ]
        ring
      _ ≤ _ := Nat.mul_le_mul_left 3 hprev.le

/-- If the target scale is below one block, use exponent zero.
Otherwise round the available block length down to a power of three. -/
lemma primary_exponent (d : ℕ) (hd : 1 ≤ d) (R : ℝ) :
    ∃ j : ℕ, 1/(96*36*2048^2)*R ≤ ((d*3^j : ℕ):ℝ)/32 ∧
      (j = 0 ∨ 36*2048^2*((d*3^j : ℕ):ℝ) ≤ R) := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hp : 0 < 36*2048^2*(d:ℝ) := by positivity
  rcases le_or_gt 1 (R/(36*2048^2*(d:ℝ))) with h | h
  · obtain ⟨j,hlo,hhi⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ) < 3)
    rw [le_div_iff₀ hp] at hlo
    rw [div_lt_iff₀ hp,pow_succ] at hhi
    refine ⟨j,?_,Or.inr ?_⟩
    · push_cast
      linarith only [hhi]
    · push_cast
      linarith only [hlo]
  · refine ⟨0,?_,Or.inl rfl⟩
    rw [div_lt_iff₀ hp] at h
    rw [pow_zero,mul_one]
    linarith only [h,hd']

end Dense50.Lower
