module
public import Dense50.LastInput
public import Dense50.UniversalOrder
import Mathlib.Data.Fintype.Sets
/-! A common subgroup chosen before the entire last input law.
The main inequality is in nats, with the index converted to bits. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq G] [DecidableEq I] in
theorem rank_convert (a : I → Point G) (hn : 1 ≤ Fintype.card I)
    {δ C : ℝ} (hd : 0 < δ) {T : Flat G}
    (e : tax ⊤ T ≤ C*((∏ i,loss ⊤ (a i))/δ)^((Fintype.card I:ℝ)⁻¹)) :
    (codim T:ℝ) ≤ C*((∏ i,bits (a i))/δ)^((Fintype.card I:ℝ)⁻¹) := by
  have l := pos_two
  have u : 0 ≤ ∏ i,bits (a i) := prod_nonneg fun _ _ => bits_nonneg _
  simp only [bits_loss,prod_mul_distrib,prod_const,card_univ] at e
  rw [tax_top,mul_div_right_comm,Real.mul_rpow (div_nonneg u hd.le) (by positivity),
      Real.pow_rpow_inv_natCast l.le (by omega),←mul_assoc] at e
  exact le_of_mul_le_mul_right e l

theorem universal_entropy :
    ∃ C : ℝ, 0 < C ∧
    ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module (ZMod 2) E],
    ∀ (J : Type) [Fintype J] [DecidableEq J] (a : J → Point E), 1 ≤ Fintype.card J →
    ∀ δ : ℝ, 0 < δ → ∃ T : Flat E,
      (codim T:ℝ) ≤ C*((∏ i,bits (a i))/δ)^((Fintype.card J:ℝ)⁻¹) ∧
      ∀ y : Point E, residual T ((∑ i,a i)+y) ≤ δ*loss ⊤ y := by
  obtain ⟨A,pa,k⟩ := all_powers all_input
  refine ⟨2*(8*exp 2*A),by positivity,?_⟩
  intro E _ _ _ _ J _ _ a hn δ hd
  let _ : Fintype (Flat E) := Fintype.ofInjective (fun V : Flat E => (V : Set E))
    (fun _ _ e => SetLike.coe_injective e)
  let r (V : (Flat E)ᵒᵈ) := tax ⊤ (OrderDual.ofDual V)
  let g (y : Point E) (V : (Flat E)ᵒᵈ) := residual (OrderDual.ofDual V) ((∑ i,a i)+y)
  let c (y : Point E) := δ/2 * loss ⊤ y
  let R := 8*exp 2*A*((∏ i,loss ⊤ (a i))/δ)^((Fintype.card J:ℝ)⁻¹)
  have r₀ : ∀ V, 0 ≤ r V := fun V => cost_nonneg le_top
  have rs : StrictMono r := fun _ _ lt => tax_strict lt
  have rm : ∀ V W, r (V ⊓ W) + r (V ⊔ W) = r V + r W := by
    intro V W
    rw [add_comm (r (V ⊓ W))]
    exact tax_modular (OrderDual.ofDual V) (OrderDual.ofDual W)
  have g₀ : ∀ y V, 0 ≤ g y V := fun _ _ => residual_nonneg _ _
  have gd : ∀ y, Antitone (g y) := fun y _ _ h => res_anti _ h
  have gs : ∀ y V W, g y (V ⊓ W) + g y (V ⊔ W) ≤ g y V + g y W := by
    intro y V W
    rw [add_comm (g y (V ⊓ W))]
    exact res_sub _ (OrderDual.ofDual V) (OrderDual.ofDual W)
  have init : ∃ V, r V ≤ R := by
    refine ⟨OrderDual.toDual (⊤ : Flat E),?_⟩
    change tax (⊤ : Flat E) ⊤ ≤ R
    rw [show tax (⊤ : Flat E) ⊤ = 0 from sub_self _]
    have e : 0 ≤ ∏ i, loss ⊤ (a i) :=
      prod_nonneg fun i _ => by rw [bits_loss]; exact mul_nonneg (bits_nonneg _) pos_two.le
    unfold R
    positivity
  have step : ∀ (D : Type) [Fintype D] (b : D → Point E) (w : D → ℝ),
      (∀ i, 0 ≤ w i) → (∑ i,w i)=1 → ∃ V, r V ≤ R ∧
      (∑ i,w i*g (b i) V) ≤ ∑ i,w i*c (b i) := by
    intro D _ b w hw hsum
    obtain ⟨V,hV,h⟩ := input_game A pa k a hn hd D b w hw hsum
    exact ⟨OrderDual.toDual V,hV,h⟩
  have hR := (r₀ init.choose).trans init.choose_spec
  obtain ⟨V,hV,h⟩ := simultaneous r g c R r₀ rs rm g₀ gd gs hR init step
  refine ⟨OrderDual.ofDual V,rank_convert a hn hd ?_,?_⟩
  · rw [mul_assoc (2:ℝ)]
    exact hV
  intro y
  exact (h y).trans_eq (by unfold c;ring)

/-- The subgroup is independent of the last law even at the level of
total variation, with a prescribed last-input deficiency budget. -/
theorem universal_periods :
    ∃ C : ℝ, 0 < C ∧
    ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module (ZMod 2) E],
    ∀ (J : Type) [Fintype J] [DecidableEq J] (a : J → Point E), 1 ≤ Fintype.card J →
    ∀ d η : ℝ, 0 < d → 0 < η → ∃ T : Flat E,
      (codim T:ℝ) ≤ C*((∏ i,bits (a i))*d/η^2)^((Fintype.card J:ℝ)⁻¹) ∧
      ∀ y : Point E, bits y ≤ d →
      ∀ v ∈ T, ∀ D : E → Bool, |swing ((∑ i,a i)+y) v D| < η := by
  obtain ⟨C,hC,k⟩ := universal_entropy
  refine ⟨8*C,by positivity,?_⟩
  intro E _ _ _ _ J _ _ a n d η hd he
  obtain ⟨T,t,h⟩ := k E J a n (η^2/(8*d)) (by positivity)
  have nj : 1 ≤ (Fintype.card J:ℝ) := by exact_mod_cast n
  have u : 0 ≤ ∏ i,bits (a i) := prod_nonneg fun _ _ => bits_nonneg _
  refine ⟨T,t.trans ?_,?_⟩
  · rw [show (∏ i,bits (a i))/(η^2/(8*d)) = 8*((∏ i,bits (a i))*d/η^2) by field_simp,
        Real.mul_rpow (by norm_num : (0:ℝ)≤8) (by positivity), ←mul_assoc,mul_comm C]
    have b := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤8) (inv_le_one_of_one_le₀ nj)
    rw [rpow_one] at b
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b hC.le) (by positivity)
  intro y hy v hv D
  let z := (∑ i,a i)+y
  have b : swing z v D ^ 2 ≤ 4*residual T z := by
    simpa only [conv,foldLaw,Dense50.h,cut,avg_bind,avg_pure,residual] using tv_est z T 0 hv D
  have e : loss ⊤ y ≤ d := by
    rw [bits_loss]
    refine (mul_le_of_le_one_right (bits_nonneg _) ?_).trans hy
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have r : residual T z ≤ η^2/8 := (h y).trans
    ((mul_le_mul_of_nonneg_left e (by positivity)).trans_eq (by field_simp))
  apply lt_of_not_ge
  intro ge
  have q := sq_le_sq.mpr (by rwa [abs_of_pos he] : |η| ≤ |swing z v D|)
  linarith only [b,r,q,sq_pos_of_pos he]

#print axioms universal_entropy
#print axioms universal_periods
end Dense50
