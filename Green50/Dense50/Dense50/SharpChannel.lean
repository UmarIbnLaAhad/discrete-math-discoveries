module
public import Dense50.Channel
import Mathlib.Tactic.FieldSimp
/-! The same quotient controls residual entropy for every possible last input. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

theorem relative_channel :
    ∃ C : ℝ, 0 < C ∧
    ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module (ZMod 2) E],
    ∀ (J : Type) [Fintype J] [DecidableEq J] (a : J → Point E), 1 ≤ Fintype.card J →
    ∀ δ : ℝ, 0 < δ → ∃ T : Flat E,
      (codim T:ℝ) ≤ C*((∏ i,bits (a i))/δ)^((Fintype.card J:ℝ)⁻¹) ∧
      ∀ y : Point E, residual T ((∑ i,a i)+y) ≤ δ*residual T y := by
  obtain ⟨C,hC,f⟩ := universal_entropy
  obtain ⟨K,hK,g⟩ := sdpi
  refine ⟨2*C*(1+2*K),by positivity,?_⟩
  intro E _ _ _ _ J _ _ a n δ hd
  let l := δ/(2*K)
  have pl : 0 < l := by unfold l; positivity
  obtain ⟨T,t,c⟩ := f E J a n _ pl
  obtain ⟨U,b,v⟩ := channel_refine _ pl c
  refine ⟨U,?_,?_⟩
  · rw [tax_top,tax_top,←mul_assoc] at b
    have d := le_of_mul_le_mul_right b pos_two
    let R := (∏ i,bits (a i))/δ
    have pp : 0 ≤ ∏ i,bits (a i) := prod_nonneg fun _ _ => bits_nonneg _
    have pr : 0 ≤ R := div_nonneg pp hd.le
    have nj : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast n
    have e : (2*K)^((Fintype.card J:ℝ)⁻¹) ≤ 1+2*K := by
      refine (rpow_le_rpow (by positivity : 0 ≤ 2*K)
        (by linarith : 2*K ≤ 1+2*K) (by positivity : 0 ≤ (Fintype.card J:ℝ)⁻¹)).trans ?_
      exact (rpow_le_rpow_of_exponent_le (by linarith) (inv_le_one_of_one_le₀ nj)).trans_eq (rpow_one _)
    rw [show (∏ i,bits (a i))/l = 2*K*R by unfold l R; field_simp,
        mul_rpow (by positivity) pr] at t
    change (codim U:ℝ) ≤ 2*C*(1+2*K)*R^((Fintype.card J:ℝ)⁻¹)
    linarith only [d,t,mul_le_mul_of_nonneg_left e
      (by positivity : 0 ≤ C*R^((Fintype.card J:ℝ)⁻¹))]
  intro y
  have h := g E U _ (cut (Family.pure y) U) (2*l) (by positivity)
    (fits_cut _ _) (fits_cut _ _) v
  rw [show K*(2*l)=δ by unfold l; field_simp,← pure_res] at h
  exact (pair_cut _ _ _).trans h

#print axioms relative_channel
end Dense50
