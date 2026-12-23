module
public import Dense50.CurvGrowth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A direct interface from the positive-ratio witnesses in the common
restriction argument to (F) and (G). No entropy operations are postulated. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section
namespace Dense50

/-- A witness for each positive strict lower bound on the batch ratio.
The parameter C is allowed to depend on R (so on ε=1/(2^R)^2) alone.
The adjacent bounds are evaluated at the enlarged parameter 3l/2. -/
def CurvWitnesses (M : ℕ → ℝ → ℝ) : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
    ∀ j : ℕ, ∀ l : ℝ, 0 < l → ∀ x : ℝ, 0 < x → x < M (j+1) l →
    ∃ h : ℝ, ∃ b : ℕ → ℝ, 0 < h ∧
      (∀ a : ℕ, 1 ≤ a → 0 ≤ b a) ∧
      (∀ a c : ℕ, 1 ≤ a → a ≤ c → b a ≤ b c) ∧
      CurvatureEstimate b (2^j) (2^R) l h C ∧
      x ≤ b (2^(j+1)) / ((2:ℝ)^(j+1)*h) ∧
      b (2^j) / ((2:ℝ)^j*h) ≤ M j (3/2*l) ∧
      b (2^(j+1+R)) / ((2:ℝ)^(j+1+R)*h) ≤ M (j+1+R) (3/2*l)

theorem curv_dyadic_ratio {R j : ℕ} (hR : 1 ≤ R)
    {l h C : ℝ} (hl : 0 ≤ l) (hh : 0 < h) (hC : 0 ≤ C)
    {b : ℕ → ℝ}
    (h₀ : ∀ a : ℕ, 1 ≤ a → 0 ≤ b a)
    (hm : ∀ a c : ℕ, 1 ≤ a → a ≤ c → b a ≤ b c)
    (hc : CurvatureEstimate b (2^j) (2^R) l h C)
    {u v : ℝ} (lo : b (2^j) / ((2:ℝ)^j*h) ≤ u)
    (hi : b (2^(j+1+R)) / ((2:ℝ)^(j+1+R)*h) ≤ v) :
    b (2^(j+1)) / ((2:ℝ)^(j+1)*h) ≤
      u + 5 / (2:ℝ)^R * v + (3*C*(2:ℝ)^R)*(2:ℝ)^(j+1)*l := by
  have pr : 1 ≤ (2:ℕ)^j := one_le_pow₀ (by decide)
  have pn : 2 ≤ (2:ℕ)^R := by
    simpa using pow_le_pow_right₀ (show (1:ℕ) ≤ 2 by decide) hR
  have e : (2:ℕ)*2^j = 2^(j+1) := (pow_succ' 2 j).symm
  have g : (2:ℕ)^R*(2*2^j) = 2^(j+1+R) := by rw [e, pow_add _ (j+1) R, mul_comm]
  have a := curvature_ratio pr pn hl hh hC h₀ hm hc (u := u) (v := v)
  rw [g, e] at a
  push_cast at a
  exact a lo hi

theorem recurrence_of_witnesses {M : ℕ → ℝ → ℝ}
    (nonneg : ∀ j : ℕ, ∀ l : ℝ, 0 < l → 0 ≤ M j l) (w : CurvWitnesses M) :
    CurvRecurrence M := by
  intro R hR
  obtain ⟨C,hC,q⟩ := w R hR
  refine ⟨3*C*(2:ℝ)^R,by positivity,?_⟩
  intro j l hl
  have lp : 0 < 3/2*l := by positivity
  have n₁ := nonneg j _ lp
  have n₂ := nonneg (j+1+R) _ lp
  by_contra! bad
  obtain ⟨x,hx,hx'⟩ := exists_between bad
  have xp : 0 < x := lt_of_le_of_lt (by positivity) hx
  obtain ⟨h,b,hh,h₀,hm,hc,s,lo,hi⟩ := q j l hl x xp hx'
  exact hx.not_ge (s.trans (curv_dyadic_ratio hR hl.le hh hC h₀ hm hc lo hi))

theorem power_of_witnesses {M : ℕ → ℝ → ℝ}
    (zero : ∀ l : ℝ, 0 < l → M 0 l = 0)
    (nonneg : ∀ j : ℕ, ∀ l : ℝ, 0 < l → 0 ≤ M j l)
    (cap : ∀ j : ℕ, ∀ l : ℝ, 0 < l → M j l ≤ 1)
    (w : CurvWitnesses M) {β : ℝ} (hβ : 0 < β) (hb : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℝ, 0 < l → M 1 l ≤ C*l^β :=
  curv_two zero cap (recurrence_of_witnesses nonneg w) hβ hb

#print axioms curvature_bound
#print axioms recurrence_of_witnesses
#print axioms curv_power
#print axioms power_of_witnesses
end Dense50
