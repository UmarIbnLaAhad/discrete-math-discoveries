module
public import Dense50.RampMoments

/-! A quadratic lower bound on the coordinate slope of the clipped statistic. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Dense50.Lower
variable {I : Type} [Fintype I]

namespace Ramp

def slope (M r s : ℝ) : ℝ := (clipped M r (s + 1) - clipped M r (s - 1)) / 2

lemma slope_nonneg {M r s : ℝ} (hr : 0 ≤ r) : 0 ≤ slope M r s := by
  have h : clipped M r (s-1) ≤ clipped M r (s+1) := by
    apply min_le_min le_rfl
    apply max_le_max le_rfl
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact div_nonneg (sub_nonneg.mpr h) (by norm_num)

lemma clipped_eq {M r s : ℝ} (hr : 0 < r)
    (hl : M - 32*r ≤ s) (hu : s ≤ M + 8*r) :
    clipped M r s = (s - (M - 32*r))/(40*r) := by
  have hn : 0 ≤ (s - (M - 32*r))/(40*r) :=
    div_nonneg (sub_nonneg.mpr hl) (by positivity)
  have hh : (s - (M - 32*r))/(40*r) ≤ 1 :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 40*r)).mpr (by linarith)
  rw [clipped,max_eq_right hn,min_eq_right hh]

lemma slope_lower {M r s μ : ℝ} (hr : 1 ≤ r)
    (hl : M - 28*r ≤ μ) (hu : μ ≤ M) (b : Bool) :
    1/(40*r) - (1/(160*r^3)) * (s-μ)^2 ≤ slope M r (s - signBit b) := by
  have hr' : 0 < r := by linarith
  have hb : -1 ≤ signBit b ∧ signBit b ≤ 1 := by cases b <;> norm_num [signBit]
  by_cases h : |s - μ| ≤ 2*r
  · obtain ⟨h₁,h₂⟩ := abs_le.mp h
    have hc : slope M r (s - signBit b) = 1/(40*r) := by
      unfold slope
      rw [clipped_eq (M := M) (s := s - signBit b + 1) hr' (by linarith) (by linarith),
        clipped_eq (M := M) (s := s - signBit b - 1) hr' (by linarith) (by linarith)]
      ring
    rw [hc]
    exact sub_le_self _ (by positivity)
  · have hs : (2*r)^2 ≤ (s-μ)^2 := by
      rw [← sq_abs (s-μ)]
      exact pow_le_pow_left₀ (by positivity) (le_of_not_ge h) _
    apply le_trans _ (slope_nonneg hr'.le)
    field_simp
    nlinarith

lemma avg_slope_lower {z : I → ℝ} (hz : ∀ i, |z i| ≤ 1) {M r : ℝ} (hr : 1 ≤ r)
    (hsq : r^2 = (Fintype.card I : ℝ)) (hl : M - 28*r ≤ ∑ i, z i)
    (hu : (∑ i, z i) ≤ M) (i : I) :
    3 / (160*r) ≤ avg z (fun s ↦ slope M r (total s - signBit (s i))) := by
  have hpos : 0 < r := by linarith
  have hv : avg z (fun s ↦ (total s - ∑ j, z j)^2) ≤ r^2 := hsq.symm ▸ variance z
  calc
    3 / (160*r) = 1/(40*r) - 1/(160*r^3)*r^2 := by field_simp; ring
    _ ≤ 1/(40*r) - 1/(160*r^3)*avg z (fun s ↦ (total s - ∑ j, z j)^2) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hv (by positivity)) _
    _ = avg z (fun s ↦ 1/(40*r) - 1/(160*r^3)*(total s - ∑ j, z j)^2) := by
      rw [avg_sub,avg_const,avg_mul]
    _ ≤ _ := avg_mono hz fun s ↦ slope_lower hr hl hu (s i)

lemma avg_slope_nonneg {z : I → ℝ} (hz : ∀ i, |z i| ≤ 1) {M r : ℝ}
    (hr : 0 ≤ r) (i : I) :
    0 ≤ avg z (fun s ↦ slope M r (total s - signBit (s i))) :=
  (avg_const z 0).symm.le.trans (avg_mono hz fun _ ↦ slope_nonneg hr)

lemma one_coordinate (z w : I → ℝ) (M : ℝ) (i : I)
    (h : ∀ j, j ≠ i → z j = w j) :
    ramp z M - ramp w M = (z i - w i) * avg w (fun s ↦
      slope M (Real.sqrt (Fintype.card I)) (total s - signBit (s i))) := by
  let f (s : I → Bool) := clipped M (Real.sqrt (Fintype.card I)) (total s)
  change avg z f - avg w f = _
  rw [avg_condition z w i h f, avg_condition w w i (fun _ _ ↦ rfl) f,
    ← avg_sub,← avg_mul]
  apply avg_congr
  intro s
  dsimp only [f]
  simp only [total_update, signProb, signBit, slope, Bool.false_eq_true,
    ite_true, ite_false, sub_eq_add_neg]
  ring

end Ramp
end Dense50.Lower
