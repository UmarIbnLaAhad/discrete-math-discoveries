module
public import Dense50.FinalGrowthCore
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Summing the adjacent differences gives an endpoint linear estimate
in the batch size times the spread parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section
namespace Dense50

/-- Explicit constants at the endpoint. -/
theorem endpoint_explicit {B : ℕ → ℝ → ℝ} {K : ℝ}
    (hK : 1 ≤ K)
    (zero : ∀ l : ℝ, 0 < l → B 0 l = 0)
    (nonneg : ∀ j : ℕ, ∀ l : ℝ, 0 < l → 0 ≤ B j l)
    (cap : ∀ j : ℕ, ∀ l : ℝ, 0 < l → B j l ≤ 1)
    (rec : EndpointRecurrence B K)
    (j : ℕ) {l : ℝ} (hl : 0 < l) :
    B j l ≤ 4*(100*K)^3 * (2:ℝ)^j * l := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  induction j with
  | zero => rw [zero l hl]; positivity
  | succ i ih =>
    have e := endpoint_increment hK nonneg cap rec i hl
    rw [pow_succ (2:ℝ) i] at e ⊢
    linarith only [e,ih]

theorem endpoint_growth {B : ℕ → ℝ → ℝ} {K : ℝ}
    (hK : 1 ≤ K)
    (zero : ∀ l : ℝ, 0 < l → B 0 l = 0)
    (nonneg : ∀ j : ℕ, ∀ l : ℝ, 0 < l → 0 ≤ B j l)
    (cap : ∀ j : ℕ, ∀ l : ℝ, 0 < l → B j l ≤ 1)
    (rec : EndpointRecurrence B K) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ l : ℝ, 0 < l → B j l ≤ C*(2:ℝ)^j*l := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  exact ⟨4*(100*K)^3,by positivity,fun j _ hl => endpoint_explicit hK zero nonneg cap rec j hl⟩

#print axioms endpoint_increment
#print axioms endpoint_explicit
#print axioms endpoint_growth
end Dense50
