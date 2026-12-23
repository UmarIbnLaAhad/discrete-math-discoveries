module
public import Support50.Triple
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Density
/-! The three-set inequality gives the degree bound log₂(1/α) / log₂ φ,
where α is the density of the original A. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section

open Finset
namespace Support50

open scoped Pointwise
open MvPolynomial
variable {n : ℕ} {A : Finset (V n)}

lemma log_bound (a : A.Nonempty) {d : ℕ}
    (b : H^d * (A.card:ℝ)^3 ≤ 8^n) :
    (d : ℝ) ≤ (Real.log 2 / Real.log φ) * (Real.log (1 / (A.dens : ℝ)) / Real.log 2) := by
  have aa : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr a
  have hp := H_pos
  have l := Real.log_le_log (by positivity) b
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow, Real.log_pow, H_eq, Real.log_pow,
      show (8:ℝ)=2^3 by norm_num,Real.log_pow] at l
  push_cast at l
  have dens : (A.dens:ℝ) = (A.card:ℝ)/2^n := by
    simp [Finset.dens,V,F,ZMod.card]
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [dens,one_div,inv_div,Real.log_div (by positivity) aa.ne',Real.log_pow,
      div_mul_div_comm,mul_comm (Real.log φ) (Real.log 2),mul_div_mul_left _ _ h2.ne',
      le_div_iff₀ (Real.log_pos φ_gt_one)]
  linarith only [l]

theorem support_low_degree (a : A.Nonempty) :
    ∃ p : Poly n, (∃ x, eval x p ≠ 0) ∧
      (∀ z, eval z p ≠ 0 → z ∈ (3:ℕ) • A) ∧
      (p.totalDegree : ℝ) ≤ (Real.log 2 / Real.log φ) * (Real.log (1 / (A.dens : ℝ)) / Real.log 2) := by
  obtain ⟨p,h,k,l⟩ := threefold a
  exact ⟨p,h,k,log_bound a l⟩

#print axioms support_low_degree
