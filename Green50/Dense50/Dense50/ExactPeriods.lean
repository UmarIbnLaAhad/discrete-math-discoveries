module
public import Dense50.Exact
public import Dense50.PolySteps
public import Dense50.Support
import Mathlib.Tactic.FieldSimp

/-! The exact endpoint for every number of summands, in bits. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

theorem exact_parameters (q : AllInput) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y : ℝ, 1 ≤ y → ∀ j : ℕ, 1 ≤ j →
      ∃ l : ℝ, ∃ w : ℝ, 0 < l ∧ 0 < w ∧ l * (C*y^((j:ℝ)⁻¹)) = 1 ∧
      w^j = y⁻¹ ∧ UniformSteps l w j := by
  obtain ⟨D,hD,k⟩ := exact_contraction
  have pd : 0 < D := zero_lt_one.trans_le hD
  refine ⟨16*D,by linarith,?_⟩
  intro y hy j hj
  have py : 0 < y := zero_lt_one.trans_le hy
  have pj : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  let w := (y^((j:ℝ)⁻¹))⁻¹
  have pw : 0 < w := by unfold w; positivity
  have uw : w ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow hy (by positivity))
  let l := w/(16*D)
  have pl : 0 < l := by unfold l; positivity
  refine ⟨l,w,pl,pw,?_,?_,?_⟩
  · unfold l w
    field_simp
  · unfold w
    rw [inv_pow,←Real.rpow_natCast,Real.rpow_inv_rpow py.le pj.ne']
  · refine steps q pw uw pl pd (le_refl (1:ℝ)) (fun t ht => by rw [rpow_one]; exact k t ht) j ?_
    intro i _
    rw [rpow_one,pow_succ]
    unfold l
    exact le_of_eq (by field_simp)

def SharpPeriods (D : ℝ) :=
  ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module (ZMod 2) E],
    ∀ (j : ℕ), 1 ≤ j → ∀ (a : Point E) (η : ℝ), 0 < η → ∃ T : Flat E,
      (codim T : ℝ) ≤ bits a * (D*(1+4*log 2*bits a/η^2)^((j:ℝ)⁻¹)) ∧
      ∀ v ∈ T, ∀ A : E → Bool, |swing (conv a j) v A| < η

theorem exact_periods (q : AllInput) :
    ∃ D : ℝ, 1 ≤ D ∧ SharpPeriods D := by
  obtain ⟨D,hd,k⟩ := exact_parameters q
  refine ⟨D,hd,?_⟩
  intro E _ _ _ _ j hj a η hη
  let P := Family.pure a
  have hP : Fits P ⊤ := pure_fit (fun _ _ _ _ => Submodule.mem_top)
  have d := bits_nonneg a
  have hl := pos_two
  let y := 1+4*log 2*bits a/η^2
  have by1 : 1 ≤ y := le_add_of_nonneg_right (by positivity)
  have py : 0 < y := zero_lt_one.trans_le by1
  obtain ⟨l,w,pl,pw,c,wj,st⟩ := k y by1 j hj
  obtain ⟨T,ht,cost,v⟩ := regular hP l
  have hpa : h ⊤ P = bits a * log 2 := by rw [h,Family.avg_pure,bits_loss]
  rw [tax_top,hpa] at cost
  refine ⟨T,?_,?_⟩
  · apply le_of_mul_le_mul_left _ pl
    rw [mul_left_comm l, c, mul_one]
    exact le_of_mul_le_mul_right (by rwa [mul_assoc]) hl
  · have f := st E T _ (fits_cut P T) v
    rw [wj,h_cut _ ⊤,hpa] at f
    have g := f.trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (profile_nonneg hP ht)) (by positivity))
    have small : 4*(y⁻¹ * (bits a * log 2)) < η^2 := by
      rw [show 4*(y⁻¹ * (bits a * log 2)) = (4*log 2*bits a)/y by rw [div_eq_mul_inv]; ring,
          div_lt_iff₀ py]
      unfold y
      rw [mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]
      linarith only [sq_pos_of_pos hη]
    intro b hb A
    have z := tv_est a T j hb A
    change (swing (conv a j) b A)^2 ≤ 4*h T (foldLaw (cut P T) j) at z
    apply lt_of_not_ge
    intro ge
    have eq := sq_le_sq.mpr (by rwa [abs_of_pos hη] : |η| ≤ |swing (conv a j) b A|)
    linarith only [eq,z,g,small]

#print axioms exact_periods
end Dense50
