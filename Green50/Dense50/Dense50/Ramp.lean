module
public import Dense50.RampSlope

/-! The exact loss estimate for the clipped statistic. Finite coordinate changes
give its lower bound without differentiating the polynomial expectation. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Dense50.Lower
variable {I : Type} [Fintype I]

namespace Ramp

private lemma change_sum {z w : I → ℝ} (i : I) (h : ∀ j, j ≠ i → z j = w j) :
    (∑ j, z j) - (∑ j, w j) = z i - w i := by
  rw [← sum_sub_distrib]
  exact sum_eq_single i (fun j _ hj ↦ sub_eq_zero.mpr (h j hj))
    (fun hbad ↦ (hbad (mem_univ _)).elim)

lemma sweep {x y : I → ℝ} (M c : ℝ) (hxy : ∀ i, y i ≤ x i)
    (h : ∀ w : I → ℝ, (∀ j, y j ≤ w j ∧ w j ≤ x j) → ∀ i : I,
      c ≤ avg w (fun s ↦ slope M (Real.sqrt (Fintype.card I)) (total s - signBit (s i)))) :
    c * ((∑ j, x j) - ∑ j, y j) ≤ ramp x M - ramp y M := by
  let mix (A : Finset I) (j : I) := if j ∈ A then x j else y j
  have hm (A : Finset I) (j : I) : y j ≤ mix A j ∧ mix A j ≤ x j := by
    unfold mix
    split <;> simp [hxy]
  have ha (A : Finset I) :
      c * ((∑ j, mix A j) - ∑ j, y j) ≤ ramp (mix A) M - ramp y M := by
    induction A using Finset.induction_on with
    | empty => simp [mix]
    | @insert i A hi ih =>
      have he (j : I) (hj : j ≠ i) : mix (insert i A) j = mix A j := by simp [mix,hj]
      have hh : 0 ≤ mix (insert i A) i - mix A i := by
        simpa [mix,hi] using sub_nonneg.mpr (hxy i)
      have h₁ := mul_le_mul_of_nonneg_left (h _ (hm A) i) hh
      rw [← one_coordinate _ _ _ _ he, ← change_sum i he, mul_comm _ c] at h₁
      linarith
  simpa [mix] using ha univ

omit [Fintype I] in
private lemma box_bound {x y w : I → ℝ}
    (h : ∀ i, -1 ≤ y i ∧ y i ≤ x i ∧ x i ≤ 1)
    (hw : ∀ i, y i ≤ w i ∧ w i ≤ x i) : ∀ i, |w i| ≤ 1 :=
  fun i ↦ abs_le.mpr ⟨(h i).1.trans (hw i).1, (hw i).2.trans (h i).2.2⟩

lemma monotone {x y : I → ℝ} (M : ℝ) (h : ∀ i, -1 ≤ y i ∧ y i ≤ x i ∧ x i ≤ 1) :
    ramp y M ≤ ramp x M := by
  have h₁ := sweep M 0 (fun i ↦ (h i).2.1) (fun _ hw i ↦
    avg_slope_nonneg (M := M) (box_bound h hw) (Real.sqrt_nonneg _) i)
  simpa using h₁

lemma within {x y : I → ℝ} {M r : ℝ} (hr : 1 ≤ r)
    (he : r = Real.sqrt (Fintype.card I)) (h : ∀ i, -1 ≤ y i ∧ y i ≤ x i ∧ x i ≤ 1)
    (hb : M - 28 * r ≤ ∑ j, y j) (ht : (∑ j, x j) ≤ M) :
    3/(160*r) * ((∑ j, x j) - ∑ j, y j) ≤ ramp x M - ramp y M := by
  apply sweep M _ (fun i ↦ (h i).2.1)
  intro w hw i
  rw [← he]
  apply avg_slope_lower (box_bound h hw) hr (by rw [he,Real.sq_sqrt (by positivity)])
  · exact hb.trans (sum_le_sum fun j _ ↦ (hw j).1)
  · exact (sum_le_sum fun j _ ↦ (hw j).2).trans ht

end Ramp

theorem ramp_gap [Nonempty I] (x y : I → ℝ)
    (h : ∀ i, -1 ≤ y i ∧ y i ≤ x i ∧ x i ≤ 1) :
    3 / (160 * Real.sqrt (Fintype.card I)) *
      min ((∑ i, x i) - ∑ i, y i) (28 * Real.sqrt (Fintype.card I)) ≤
    ramp x (∑ i, x i) - ramp y (∑ i, x i) := by
  let r := Real.sqrt (Fintype.card I)
  let M := ∑ i, x i
  let D := M - ∑ i, y i
  have hcard : (1 : ℝ) ≤ Fintype.card I := by
    exact_mod_cast Fintype.card_pos (α := I)
  have hr : 1 ≤ r := by simpa [r] using Real.sqrt_le_sqrt hcard
  change 3 / (160 * r) * min D (28*r) ≤ ramp x M - ramp y M
  by_cases hd : D ≤ 28*r
  · rw [min_eq_left hd]
    have hb : M - 28*r ≤ ∑ i, y i := by unfold D at hd; linarith
    exact Ramp.within hr rfl h hb le_rfl
  rw [min_eq_right (le_of_not_ge hd)]
  have hp : 0 < D := by linarith
  let t : ℝ := (28*r)/D
  have ht₀ : 0 ≤ t := div_nonneg (by linarith) hp.le
  have ht₁ : t ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  let w : I → ℝ := fun i ↦ x i - t * (x i - y i)
  have hw (i : I) : y i ≤ w i ∧ w i ≤ x i := by
    have hpos := sub_nonneg.mpr (h i).2.1
    unfold w
    constructor
    · linarith [mul_le_of_le_one_left hpos ht₁]
    · exact sub_le_self _ (mul_nonneg ht₀ hpos)
  have he : M - ∑ i, w i = 28*r := by
    calc
      _ = t*D := by
        simp only [w,sum_sub_distrib,← mul_sum]
        unfold M D
        ring
      _ = 28*r := div_mul_cancel₀ _ hp.ne'
  have hb : M - 28*r ≤ ∑ i, w i := by linarith
  have hwx (i : I) : -1 ≤ w i ∧ w i ≤ x i ∧ x i ≤ 1 :=
    ⟨(h i).1.trans (hw i).1, (hw i).2, (h i).2.2⟩
  have hwy (i : I) : -1 ≤ y i ∧ y i ≤ w i ∧ w i ≤ 1 :=
    ⟨(h i).1, (hw i).1, (hw i).2.trans (h i).2.2⟩
  have hs := Ramp.within hr rfl hwx hb le_rfl
  change 3 / (160*r) * (M - ∑ i, w i) ≤ ramp x M - ramp w M at hs
  rw [he] at hs
  exact hs.trans (sub_le_sub_left (Ramp.monotone M hwy) _)

#print axioms ramp_mem
#print axioms ramp_gap

end Dense50.Lower
