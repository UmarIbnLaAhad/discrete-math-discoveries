module
public import Dense50.BlockNumbersTie
public import Dense50.BlockNumbersScale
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

/-! Quantitative parameter selection for the mixed binary sharpness example. -/

/-- The scale budget pays for one squared singleton coefficient of every
nontrivial subblock. -/
private lemma active_bound {q n D : ℕ} {R : ℝ} (hq : Odd q)
    (hD : D*q ≤ 3*n) (hR : 36*2048^2*(n:ℝ) ≤ R) :
    (2048:ℝ)^2*(D:ℝ) ≤ R * tie q ^ 2 := by
  have hc : (D:ℝ)*q ≤ 3*(n:ℝ) := by exact_mod_cast hD
  have hpos : 0 ≤ (D:ℝ) := Nat.cast_nonneg D
  have h₁ := mul_le_mul_of_nonneg_left (tie_bounds hq).1 hpos
  have h₂ := mul_le_mul_of_nonneg_right hc (sq_nonneg (tie q))
  have h₃ := mul_le_mul_of_nonneg_right hR (sq_nonneg (tie q))
  linarith only [h₁,h₂,h₃,hpos]

/-- Apply the mixed estimate to the active indices other than the primary
one, together with the primary index itself. Its deficiency contributes
the factor under the square root directly. -/
private lemma active_product {I : Type} [DecidableEq I] (i₀ : I) (d m : I → ℕ)
    (S : Finset I) (η R : ℝ) (hR : 0 < R) (hS : S.Nonempty) (hne : i₀ ∉ S)
    (ha : ∀ i ∈ S, (2048:ℝ)^2*(d i:ℝ) ≤ R * tie (m i) ^ 2)
    (hmin : ∀ T : Finset I, 2 ≤ T.card →
      η^2 * R^(T.card-1) ≤ ∏ i ∈ T, (d i:ℝ)) :
    2048*η ≤ Real.sqrt (d i₀) * ∏ i ∈ S, tie (m i) := by
  have hcard : 1 ≤ S.card := card_pos.mpr hS
  have hmix := hmin (insert i₀ S) (by rw [card_insert_of_notMem hne]; omega)
  rw [card_insert_of_notMem hne,Nat.add_sub_cancel,prod_insert hne] at hmix
  have hp : ∏ i ∈ S, ((2048:ℝ)^2*(d i:ℝ)) ≤ ∏ i ∈ S, R * tie (m i) ^ 2 :=
    prod_le_prod₀ (fun i _ => by positivity) ha
  rw [prod_mul_distrib,prod_const,prod_mul_distrib,prod_const,prod_pow] at hp
  have hk : (2048:ℝ)^2 ≤ (2048^2)^S.card := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2048^2) hcard
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _)
    (prod_nonneg (fun _ _ => (tie_pos _).le)))
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  apply le_of_mul_le_mul_right _ (pow_pos hR S.card)
  calc
    _ = (2048:ℝ)^2 * (η^2 * R^S.card) := by ring
    _ ≤ ((2048:ℝ)^2)^S.card * ((d i₀:ℝ) * ∏ i ∈ S, (d i:ℝ)) :=
      mul_le_mul hk hmix (by positivity) (by positivity)
    _ = (d i₀:ℝ) * (((2048:ℝ)^2)^S.card * ∏ i ∈ S, (d i:ℝ)) := by ring
    _ ≤ (d i₀:ℝ) * (R^S.card * (∏ i ∈ S, tie (m i))^2) :=
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Simultaneous primary and subblock lengths for all the prescribed
deficiencies, with the codimension budget and the dichotomy needed for
the two sharpness tests. The coefficient estimate works for every η. -/
theorem block_parameters {I : Type} [Fintype I] [DecidableEq I]
    (i₀ : I) (d : I → ℕ) (η R : ℝ)
    (hd : 1 ≤ d i₀) (hminD : ∀ i, d i₀ ≤ d i) (hR : 0 < R)
    (hmin : ∀ S : Finset I, 2 ≤ S.card →
      η^2 * R^(S.card-1) ≤ ∏ i ∈ S, (d i:ℝ)) :
    ∃ b : ℕ, ∃ m : ℕ → ℕ, Odd b ∧ m (d i₀) = b ∧
      (∀ i, Odd (m (d i)) ∧ m (d i) ∣ b ∧ d i₀*(b / m (d i)) ≤ d i) ∧
      (1:ℝ)/(96*36*2048^2)*R ≤ ((d i₀*b : ℕ):ℝ)/32 ∧
      ((∀ i, i ≠ i₀ → m (d i) = 1) ∨
        2048*η ≤ Real.sqrt (d i₀) * ∏ i ∈ univ.erase i₀, tie (m (d i))) := by
  obtain ⟨j,hsize,hscale⟩ := primary_exponent (d i₀) hd R
  let m := subblockLength (d i₀) j
  have hspec (i : I) := subblockLength_spec (j:=j) hd (hminD i)
  refine ⟨3^j,m,(show Odd (3:ℕ) from ⟨1,rfl⟩).pow,
    (hspec i₀).2.2.2.1 rfl,?_,hsize,?_⟩
  · intro i
    exact ⟨(hspec i).1,(hspec i).2.1,(hspec i).2.2.1⟩
  by_cases h : ∀ i, i ≠ i₀ → m (d i) = 1
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨z,hz,hmz⟩ := h
  have hlarge : 36*2048^2*((d i₀*3^j : ℕ):ℝ) ≤ R := by
    apply hscale.resolve_left
    intro hj
    have hdiv : m (d z) ∣ 3^j := (hspec z).2.1
    rw [hj,pow_zero] at hdiv
    exact hmz (Nat.eq_one_of_dvd_one hdiv)
  let S := (univ.erase i₀).filter (fun i => m (d i) ≠ 1)
  have hS : S.Nonempty :=
    ⟨z,mem_filter.mpr ⟨mem_erase.mpr ⟨hz,mem_univ _⟩,hmz⟩⟩
  have hne : i₀ ∉ S := fun hi => notMem_erase _ _ (mem_filter.mp hi).1
  have ha (i) (hi : i ∈ S) :
      (2048:ℝ)^2 * (d i:ℝ) ≤ R * tie (m (d i))^2 :=
    active_bound (hspec i).1 ((hspec i).2.2.2.2 (mem_filter.mp hi).2) hlarge
  have heq : ∏ i ∈ S, tie (m (d i)) = ∏ i ∈ univ.erase i₀, tie (m (d i)) := by
    refine prod_filter_of_ne (fun i _ hi h => hi ?_)
    rw [h,tie_one]
  rw [← heq]
  exact active_product i₀ d (fun i => m (d i)) S η R hR hS hne ha hmin

#print axioms block_parameters
end Dense50.Lower
