module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Exact endpoint for a recurrence between adjacent batch sizes.
We use the rational envelope C x / (1 + 16 δ) for the increment at
x = 2^(j+1) l. The increase in δ at the next scale compensates for the
asymmetry of the two coefficients. No monotonicity of B is required. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section
namespace Dense50


def EndpointRecurrence (B : ℕ → ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ j : ℕ, ∀ l : ℝ, 0 < l →
    let δ := K*((2:ℝ)^(j+1)*l)^(1/3:ℝ)
    δ ≤ 1/10 → B (j+1) l ≤ (1+2*δ)/3 * B (j+2) l +
      2*(1-δ)/3 * B j l

private lemma cube_root_eq {x : ℝ} (hx : 0 ≤ x) :
    (x^(1/3:ℝ))^3 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private lemma root_two_lower : 5/4 ≤ (2:ℝ)^(1/3:ℝ) := by
  by_contra! h
  have b := pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)^(1/3:ℝ)) h.le 3
  rw [cube_root_eq (by norm_num)] at b
  norm_num at b

private lemma scale_growth {K x : ℝ} (hk : 0 ≤ K) (hx : 0 ≤ x) :
    5/4 * (K*x^(1/3:ℝ)) ≤ K*(2*x)^(1/3:ℝ) := by
  rw [Real.mul_rpow (by norm_num) hx]
  have a := mul_le_mul_of_nonneg_right root_two_lower
    (show 0 ≤ K*x^(1/3:ℝ) by positivity)
  exact a.trans_eq (by ring)

/-- Above the cutoff the unit cap suffices, with room to keep the same
envelope even far above the last scale where the recurrence is used. -/
private lemma large_increment {K x d : ℝ} (hx : 0 < x) (hd : d ≤ 1)
    (hb : 1/100 ≤ K*x^(1/3:ℝ)) :
    (1+16*(K*x^(1/3:ℝ)))*d ≤ 2*(100*K)^3*x := by
  let y := 100*(K*x^(1/3:ℝ))
  have hy : 1 ≤ y := by unfold y; linarith
  have a : y ≤ y^3 := by
    exact (pow_one y).symm.le.trans (pow_le_pow_right₀ hy (by decide : 1 ≤ 3))
  have b : y^3 = (100*K)^3*x := by
    unfold y
    rw [← mul_assoc,mul_pow,cube_root_eq hx.le]
  have c : 0 ≤ 1+16*(K*x^(1/3:ℝ)) := by linarith
  refine (mul_le_of_le_one_right c hd).trans ?_
  rw [mul_assoc,← b]
  unfold y at hy a ⊢
  linarith only [hy,a]

private lemma small_increment {δ δ' d d' x C : ℝ}
    (hδ : 0 ≤ δ) (hs : δ ≤ 1/100) (hg : 5/4*δ ≤ δ')
    (hC : 0 ≤ C) (hx : 0 ≤ x)
    (rec : 2*(1-δ)*d ≤ (1+2*δ)*d')
    (prev : (1+16*δ')*d' ≤ C*(2*x)) :
    (1+16*δ)*d ≤ C*x := by
  by_cases h : 0 ≤ d'
  · have small : (1+16*δ)*(1+2*δ) ≤ (1-δ)*(1+16*δ') := by
      have h₁ : (1+16*δ)*(1+2*δ) ≤ (1-δ)*(1+16*(5/4*δ)) := by
        nlinarith only [hδ,mul_le_mul_of_nonneg_left hs hδ]
      exact h₁.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have a := mul_le_mul_of_nonneg_left rec (by positivity : 0 ≤ 1+16*δ)
    have b := mul_le_mul_of_nonneg_right small h
    have c := mul_le_mul_of_nonneg_left prev (by linarith : 0 ≤ 1-δ)
    apply le_of_mul_le_mul_left _ (show 0 < 2*(1-δ) by linarith)
    linarith only [a,b,c]
  · have a : 2*(1-δ)*d ≤ 0 := rec.trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h))
    have b : d ≤ 0 := nonpos_of_mul_nonpos_right a (by linarith)
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) b).trans (mul_nonneg hC hx)


/-- A summable bound on each difference. The estimate uses only the
recurrence on δ ≤ 1/100 and the trivial upper bound one elsewhere. -/
theorem endpoint_increment {B : ℕ → ℝ → ℝ} {K : ℝ}
    (hK : 1 ≤ K)
    (nonneg : ∀ j : ℕ, ∀ l : ℝ, 0 < l → 0 ≤ B j l)
    (cap : ∀ j : ℕ, ∀ l : ℝ, 0 < l → B j l ≤ 1)
    (rec : EndpointRecurrence B K)
    (j : ℕ) {l : ℝ} (hl : 0 < l) :
    B (j+1) l - B j l ≤ 2*(100*K)^3 * ((2:ℝ)^(j+1)*l) := by
  let x (i : ℕ) := (2:ℝ)^(i+1)*l
  let δ (i : ℕ) := K * (x i)^(1/3:ℝ)
  let d (i : ℕ) := B (i+1) l - B i l
  let C := 2*(100*K)^3
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hc : 0 < C := by unfold C; positivity
  have hx (i : ℕ) : 0 < x i := by unfold x; positivity
  have hx' (i : ℕ) : x (i+1) = 2*x i := by
    unfold x
    rw [pow_succ' 2 (i+1),mul_assoc]
  have hd (i : ℕ) : d i ≤ 1 :=
    (sub_le_self _ (nonneg i l hl)).trans (cap (i+1) l hl)
  have hδ (i : ℕ) : 0 < δ i := mul_pos hk (Real.rpow_pos_of_pos (hx i) _)
  have hg (i : ℕ) : 5/4 * δ i ≤ δ (i+1) := by
    unfold δ
    rw [hx']
    exact scale_growth hk.le (hx i).le
  have aux (s i : ℕ) (hi : 1 ≤ (2:ℝ)^s * x i) :
      (1+16*δ i)*d i ≤ C*x i := by
    induction s generalizing i with
    | zero =>
      rw [pow_zero,one_mul] at hi
      have a : 1 ≤ δ i := one_le_mul_of_one_le_of_one_le hK
        (Real.one_le_rpow hi (by norm_num))
      exact large_increment (hx i) (hd i) ((by norm_num : (1:ℝ)/100 ≤ 1).trans a)
    | succ s ih =>
      rcases le_total (1/100 : ℝ) (δ i) with hi' | hi'
      · exact large_increment (hx i) (hd i) hi'
      rw [pow_succ,mul_assoc,← hx'] at hi
      have a := ih (i+1) hi
      rw [hx'] at a
      refine small_increment (hδ i).le hi' (hg i) hc.le (hx i).le ?_ a
      have r : B (i+1) l ≤ (1+2*δ i)/3 * B (i+2) l + 2*(1-δ i)/3 * B i l :=
        rec i l hl (hi'.trans (by norm_num))
      unfold d
      linarith only [r]
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (1/x j) (by norm_num : (1:ℝ)<2)
  have e := aux s j ((div_lt_iff₀ (hx j)).mp hs).le
  change d j ≤ C*x j
  rcases le_total 0 (d j) with a|a
  · exact le_trans (le_mul_of_one_le_left a (by linarith [hδ j])) e
  · exact a.trans (mul_nonneg hc.le (hx j).le)

end Dense50
