module
public import Dense50.Powers
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Choice of the exponent and scale. All laws use natural logarithms. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

lemma expo_one (j : ℕ) : expo 1 j = (j:ℝ) := by
  induction j with
  | zero => simp [expo]
  | succ j ih => simp [expo,ih]

lemma expo_cont (j : ℕ) : Continuous (fun b => expo b j) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih => exact (ih.add continuous_const).mul continuous_id

theorem expo_choose {j : ℕ} (hj : 1 ≤ j) {s : ℝ} (hs : 1/(j:ℝ)<s) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ 1 ≤ s*expo β j := by
  have pj : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have e : 1 < s * expo 1 j := by rw [expo_one]; exact (div_lt_iff₀ pj).mp hs
  have f : Continuous (fun b => s*expo b j) := continuous_const.mul (expo_cont j)
  have t : Filter.Tendsto (fun b => s*expo b j)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (s*expo 1 j)) := f.continuousWithinAt
  have g : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Iio 1), 0<x ∧ x<1 :=
    Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)
  obtain ⟨b,⟨p,u⟩,v⟩ := (g.and (t.eventually (lt_mem_nhds e))).exists
  exact ⟨b,p,u,v.le⟩

/-- The codimension (in nats) is at most d (1+D d / δ)^s, where
δ is the desired mean entropy loss of the convolution on cosets. -/
def ResultAt (j : ℕ) (s D : ℝ) :=
  ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module (ZMod 2) E],
    ∀ (S : Flat E) (P : LawFam E), Fits P S → ∀ δ : ℝ, 0 < δ →
    ∃ T : Flat E, T ≤ S ∧ tax S T ≤ h S P*(1 + D*h S P/δ)^s ∧
      h T (foldLaw (cut P T) j) < δ

theorem scale_result (q : AllInput) {j : ℕ} (hj : 1 ≤ j) {s : ℝ} (hs : 1/(j:ℝ)<s) :
    ∃ D : ℝ, 0 < D ∧ ResultAt j s D := by
  obtain ⟨β,p,b,e⟩ := expo_choose hj hs
  obtain ⟨D,hD,k⟩ := powers q p b j
  refine ⟨D,hD,?_⟩
  intro E _ _ _ _ S P hp δ hδ
  let x := 1 + D*h S P/δ
  have dh := h_nonneg hp
  have lb : 1 ≤ x := le_add_of_nonneg_right (by positivity)
  have px : 0 < x := zero_lt_one.trans_le lb
  have ps : 0 < s := lt_of_le_of_lt (by positivity) hs
  have u := Real.one_le_rpow lb ps.le
  let l := (x^s)⁻¹
  have pl : 0 < l := by unfold l; positivity
  have ul : l ≤ 1 := inv_le_one_of_one_le₀ u
  obtain ⟨T,ht,c,v⟩ := regular hp l
  refine ⟨T,ht,?_,?_⟩
  · rw [mul_comm l,show l = (x^s)⁻¹ from rfl,← div_eq_mul_inv] at c
    exact (div_le_iff₀ (by positivity : 0 < x^s)).mp c
  · have d : h T (cut P T) ≤ h S P := by
      rw [h_cut _ S]
      exact sub_le_self _ (profile_nonneg hp ht)
    have m : l^expo β j ≤ x⁻¹ := by
      rw [show l = (x^s)⁻¹ from rfl,Real.inv_rpow (by positivity),← rpow_mul px.le]
      rw [← one_div,← one_div x]
      apply one_div_le_one_div_of_le px
      simpa only [rpow_one] using (rpow_le_rpow_of_exponent_le lb e)
    refine lt_of_le_of_lt ((k E T _ l (fits_cut _ _) pl ul v).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left m hD.le) d
      (h_nonneg (fits_cut _ _)) (by positivity))) ?_
    rw [show D*x⁻¹*h S P = D*h S P/x by rw [div_eq_mul_inv]; ring]
    apply (div_lt_iff₀ px).mpr
    unfold x
    rw [mul_add,mul_one,mul_div_cancel₀ _ hδ.ne']
    linarith only [hδ]

#print axioms scale_result
end Dense50
