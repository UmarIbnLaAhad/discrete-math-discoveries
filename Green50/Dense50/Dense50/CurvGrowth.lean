module
public import Dense50.CurvStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Power improvement from a recursion involving both a smaller batch
and a larger one. The first argument of M is the binary logarithm of the
batch size. All induction is on the second argument. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section
namespace Dense50

def CurvRecurrence (M : ℕ → ℝ → ℝ) : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ, ∀ l : ℝ, 0 < l →
    M (j+1) l ≤ M j (3/2*l) + 5 / (2:ℝ)^R * M (j+1+R) (3/2*l) +
      D*(2:ℝ)^(j+1)*l

def curvFactor (β : ℝ) (R : ℕ) : ℝ :=
  (3/4:ℝ)^β + (5/(2:ℝ)^R)*((2:ℝ)^R*(3/2))^β

lemma curvFactor_lt {β : ℝ} (hβ : 0 < β) (hb : β < 1) :
    ∃ R : ℕ, 1 ≤ R ∧ curvFactor β R < 1 := by
  let b := (2:ℝ)^β / 2
  have hb0 : 0 ≤ b := by unfold b; positivity
  have hb1 : b < 1 := by
    have e := Real.rpow_lt_rpow_of_exponent_lt (show 1 < (2:ℝ) by norm_num) hb
    rw [Real.rpow_one] at e
    unfold b
    linarith
  have ha : 0 < 1 - (3/4:ℝ)^β := sub_pos.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) hβ)
  have hp : 0 < 5 * (3/2:ℝ)^β := by positivity
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (div_pos ha hp) hb1
  have hpow : b^(r+1) < (1 - (3/4:ℝ)^β)/(5*(3/2:ℝ)^β) := by
    exact lt_of_le_of_lt (by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hb0 r) hb1.le) hr
  rw [lt_div_iff₀ hp] at hpow
  refine ⟨r+1,Nat.succ_pos _,?_⟩
  unfold curvFactor
  have h2 : ((2:ℝ)^(r+1))^β = ((2:ℝ)^β)^(r+1) := by
    rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]
  rw [Real.mul_rpow (by positivity) (by norm_num), h2]
  unfold b at hpow
  rw [div_pow] at hpow
  rw [add_comm,← lt_sub_iff_add_lt]
  refine lt_of_eq_of_lt ?_ hpow
  ring

private lemma large_scale {β x C y : ℝ}
    (hb : 0 < β) (hx : 1 ≤ x) (hC : 1 ≤ C) (hy : y ≤ 1) : y ≤ C*x^β :=
  hy.trans (one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hx hb.le))

private lemma small_scale {β x C D : ℝ} {R : ℕ}
    (hb : β < 1) (hx : 0 < x) (hx' : x ≤ 1) (hD : 0 ≤ D)
    (hc : D ≤ C*(1-curvFactor β R)) :
    C*(3/4*x)^β + 5/(2:ℝ)^R*(C*((2:ℝ)^R*(3/2)*x)^β) + D*x ≤ C*x^β := by
  have he : x ≤ x^β :=
    calc
      _ = x^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hx hx' hb.le
  have hle := (mul_le_mul_of_nonneg_left he hD).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))
  unfold curvFactor at hle
  rw [Real.mul_rpow (by norm_num) hx.le, Real.mul_rpow (by positivity) hx.le]
  linarith only [hle]

/-- From (F), simultaneously bound all dyadic batch ratios. -/
theorem curv_power {M : ℕ → ℝ → ℝ} (zero : ∀ l : ℝ, 0 < l → M 0 l = 0)
    (cap : ∀ j : ℕ, ∀ l : ℝ, 0 < l → M j l ≤ 1)
    (rec : CurvRecurrence M) {β : ℝ} (hβ : 0 < β) (hb : β < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ, ∀ l : ℝ, 0 < l →
      M j l ≤ C*((2:ℝ)^j*l)^β := by
  obtain ⟨R,hR,ht⟩ := curvFactor_lt hβ hb
  obtain ⟨D,hD,step⟩ := rec R hR
  let C := max 1 (D/(1-curvFactor β R))
  have C1 : 1 ≤ C := le_max_left _ _
  have Cp : 0 < C := lt_of_lt_of_le zero_lt_one C1
  have hc : D ≤ C*(1-curvFactor β R) :=
    (div_le_iff₀ (sub_pos.mpr ht)).mp (le_max_right _ _)
  have all (n : ℕ) (l : ℝ) (hl : 0 < l) (i : 1 ≤ (3/2:ℝ)^n*l) :
      ∀ j : ℕ, M j l ≤ C*((2:ℝ)^j*l)^β := by
    induction n generalizing l with
    | zero =>
      rw [pow_zero,one_mul] at i
      intro j
      exact large_scale hβ (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) i) C1 (cap j l hl)
    | succ n ih =>
      rw [pow_succ,mul_assoc] at i
      have a := ih (3/2*l) (by positivity) i
      intro j
      by_cases z : 1 ≤ (2:ℝ)^j*l
      · exact large_scale hβ z C1 (cap j l hl)
      cases j with
      | zero => rw [zero l hl]; positivity
      | succ j =>
        let x := (2:ℝ)^(j+1)*l
        have x1 : (2:ℝ)^j*(3/2*l) = 3/4*x := by unfold x; rw [pow_succ]; ring
        have x2 : (2:ℝ)^(j+1+R)*(3/2*l) = (2:ℝ)^R*(3/2)*x := by
          unfold x
          rw [pow_add]
          ring
        refine (step j l hl).trans ?_
        have up := add_le_add (a j) (mul_le_mul_of_nonneg_left (a (j+1+R))
          (by positivity : (0:ℝ) ≤ 5/2^R))
        refine (add_le_add up (le_refl (D*(2:ℝ)^(j+1)*l))).trans ?_
        rw [x1,x2,mul_assoc D]
        exact small_scale hb (show 0 < x by unfold x; positivity) (le_of_not_ge z) hD hc
  refine ⟨C,C1,?_⟩
  intro j l hl
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/l) (by norm_num : (1:ℝ)<3/2)
  exact all n l hl ((div_lt_iff₀ hl).mp hn).le j

/-- The two-sample estimate (G), extracted from the simultaneous bound. -/
theorem curv_two {M : ℕ → ℝ → ℝ} (zero : ∀ l : ℝ, 0 < l → M 0 l = 0)
    (cap : ∀ j : ℕ, ∀ l : ℝ, 0 < l → M j l ≤ 1)
    (rec : CurvRecurrence M) {β : ℝ} (hβ : 0 < β) (hb : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℝ, 0 < l → M 1 l ≤ C*l^β := by
  obtain ⟨K,hK,p⟩ := curv_power zero cap rec hβ hb
  have hk := lt_of_lt_of_le zero_lt_one hK
  refine ⟨K*(2:ℝ)^β,by positivity,?_⟩
  intro l hl
  have a := p 1 l hl
  rw [pow_one,Real.mul_rpow (by norm_num) hl.le,← mul_assoc] at a
  exact a

end Dense50
