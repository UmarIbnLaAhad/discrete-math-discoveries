module
public import Dense50.AllLabels
public import Dense50.ProfileOrder
/-! From an averaged estimate to an input for simultaneous selection. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family

lemma res_top (p : Point G) : residual ⊤ p = loss ⊤ p :=
  residual_fits (fun _ _ _ _ => Submodule.mem_top)

omit [DecidableEq G] in
lemma res_anti {T U : Flat G} (p : Point G) (e : T ≤ U) :
    residual T p ≤ residual U p := by
  have b := profile_mono (Family.pure p) ⊤ e
  have c : h T (cut (Family.pure p) T) ≤ h U (cut (Family.pure p) U) := by
    rw [h_cut _ ⊤,h_cut _ ⊤]
    exact sub_le_sub_left b _
  simpa only [residual_cut,avg_pure] using c

omit [DecidableEq G] in
lemma res_sub (p : Point G) (T U : Flat G) :
    residual (T⊓U) p + residual (T⊔U) p ≤ residual T p + residual U p := by
  simpa only [residual_cut,avg_pure] using cut_submodular (Family.pure p) T U

variable {I : Type} [Fintype I] [DecidableEq I]

theorem labelled_bound (A : ℝ) (pa : 0 < A)
    (k : ∀ l : ℝ, 0 < l → ∀ t : ℕ, UniformSteps l (A*l) t)
    (a : I → Point G) (n : 1 ≤ Fintype.card I)
    (Y : LawFam G) {δ : ℝ} (pδ : 0 < δ) :
    ∃ T : Flat G,
      tax ⊤ T ≤ (8*exp 2*A)*((∏ i,loss ⊤ (a i))/δ)^((Fintype.card I:ℝ)⁻¹) ∧
      (Y.avg fun y => residual T ((∑ i,a i)+y)) ≤ δ/2*h ⊤ Y := by
  have dn (p : Point G) : 0 ≤ loss ⊤ p := by
    rw [bits_loss]
    exact mul_nonneg (bits_nonneg p) pos_two.le
  have dy := h_nonneg (show Fits Y ⊤ from fun _ _ _ _ _ _ => Submodule.mem_top)
  have trivial : tax (⊤ : Flat G) ⊤ ≤ (8*exp 2*A)*((∏ i,loss ⊤ (a i))/δ)^((Fintype.card I:ℝ)⁻¹) := by
    rw [show tax (⊤ : Flat G) ⊤ = 0 from sub_self _]
    have s : 0 ≤ ∏ i, loss ⊤ (a i) := prod_nonneg fun _ _ => dn _
    positivity
  rcases dy.eq_or_lt with d|d
  · refine ⟨⊤,trivial,?_⟩
    rw [← d,mul_zero,d]
    change _ ≤ Y.avg (loss ⊤)
    apply Y.avg_le
    intro j _
    rw [res_top,add_comm,add_eq_plus]
    exact sub_le_sub_left (Point.ent_plus _ _) _
  by_cases e : ∀ i, 0 < loss ⊤ (a i)
  · exact family_bound A pa k a e n Y d pδ
  push Not at e
  obtain ⟨i,b⟩ := e
  have f : bits (a i) = 0 := by
    rw [bits_loss] at b
    exact (le_of_mul_le_mul_right (by rwa [zero_mul]) pos_two).antisymm (bits_nonneg _)
  have g := sum_loss_zero (a:=a) (i:=i) f
  refine ⟨⊤,trivial,?_⟩
  have y : (Y.avg fun y => residual ⊤ ((∑ i,a i)+y)) ≤ Y.avg (fun _ => loss ⊤ (∑ i,a i)) := by
    apply Y.avg_le
    intro j _
    rw [res_top,add_eq_plus]
    exact sub_le_sub_left (Point.ent_plus _ _) _
  rw [avg_const,g] at y
  exact y.trans (by positivity)

theorem input_game (A : ℝ) (pa : 0 < A)
    (k : ∀ l : ℝ, 0 < l → ∀ t : ℕ, UniformSteps l (A*l) t)
    (a : I → Point G) (n : 1 ≤ Fintype.card I) {δ : ℝ} (pδ : 0 < δ)
    (J : Type) [Fintype J] (b : J → Point G) (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (sum : ∑ j, w j=1) :
    ∃ T : Flat G,
      tax ⊤ T ≤ (8*exp 2*A)*((∏ i,loss ⊤ (a i))/δ)^((Fintype.card I:ℝ)⁻¹) ∧
      (∑ j, w j * residual T ((∑ i,a i)+b j)) ≤ ∑ j, w j * (δ/2*loss ⊤ (b j)) := by
  have lw : Law w := ⟨hw,sum⟩
  obtain ⟨T,c,g⟩ := labelled_bound A pa k a n (familyOn b lw) pδ
  refine ⟨T,c,?_⟩
  change (∑ j, w j * residual T ((∑ i,a i)+b j)) ≤ δ/2*(∑ j, w j * loss ⊤ (b j)) at g
  simpa only [mul_sum,mul_left_comm (δ/2)] using g

#print axioms input_game
end Dense50
