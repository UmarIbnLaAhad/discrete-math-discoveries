module
public import Dense50.Repeat
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
/-! Choose the dyadic number of trials and the regularization scale. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

variable {γ : ℝ}

theorem choose_batch (g : 0 < γ) (u : γ < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ δ : ℝ, 0 < δ → δ < 1/10 →
      ∃ j : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ 1/(2:ℝ)^j ≤ δ ∧ M j ρ ≤ δ ∧
        2/ρ ≤ A/δ^(1+γ⁻¹) := by
  obtain ⟨C,c,m⟩ := curv_power M_zero M_cap (recurrence_of_witnesses M_nonneg M_witness) g u
  have pc : 0 < C := zero_lt_one.trans_le c
  refine ⟨4*C^γ⁻¹,by positivity,?_⟩
  intro δ p b
  obtain ⟨a,ha,ha'⟩ := exists_nat_pow_near
    (show 1 ≤ 1 / δ from (le_div_iff₀ p).mpr (by linarith)) (by norm_num : (1:ℝ)<2)
  let j := a+1
  let ρ := (δ/C)^γ⁻¹/(2:ℝ)^j
  have hρ : 0 < ρ := by unfold ρ; positivity
  have t : 0 < (2:ℝ)^j := by positivity
  have lo : 1/(2:ℝ)^j ≤ δ := (div_le_iff₀ t).mpr (by
    rw [mul_comm]; exact ((div_lt_iff₀ p).mp ha').le)
  have hi : (2:ℝ)^j ≤ 2/δ := by
    unfold j
    rw [pow_succ',show 2/δ = 2*(1/δ) by ring]
    exact mul_le_mul_of_nonneg_left ha (by norm_num)
  refine ⟨j,ρ,hρ,lo,(m j ρ hρ).trans ?_,?_⟩
  · unfold ρ
    rw [mul_div_cancel₀ _ t.ne',rpow_inv_rpow (by positivity) g.ne',mul_div_cancel₀ _ pc.ne']
  · unfold ρ
    rw [div_div_eq_mul_div,div_rpow p.le pc.le,rpow_add p,rpow_one]
    calc
      _ ≤ 2*(2/δ) / (δ^γ⁻¹/C^γ⁻¹) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num)) (by positivity)
      _ = _ := by field_simp; ring

#print axioms choose_batch
end Dense50
