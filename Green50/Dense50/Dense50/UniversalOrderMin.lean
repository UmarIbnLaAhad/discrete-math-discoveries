module
public import Dense50.UniversalOrderBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Finite minimax by a strictly improving perturbation of the squared positive
violations. The proof never differentiates at zero. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section
open Finset
namespace Dense50
namespace UnivOrder

variable {X I : Type} [Fintype X] [Fintype I]

def loss (f : I → X → ℝ) (c : I → ℝ) (p : X → ℝ) : ℝ :=
  ∑ i, (max 0 (av p (f i) - c i)) ^ 2

lemma cont_loss (f : I → X → ℝ) (c : I → ℝ) :
    Continuous (loss f c) :=
  continuous_finsetSum _ (fun i _ =>
    (continuous_const.max ((cont_av (f i)).sub continuous_const)).pow 2)

lemma clip_square (u v : ℝ) {t : ℝ} (ht : t ≤ 1) :
    (max 0 ((1-t)*u + t*v))^2 ≤ ((1-t)*max 0 u + t*v)^2 := by
  rcases le_total ((1-t)*u + t*v) 0 with h | h
  · rw [max_eq_left h, zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sq_nonneg _
  · rw [max_eq_right h]
    exact pow_le_pow_left₀ h (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr ht)) le_rfl) _

lemma loss_tilt_bound (f : I → X → ℝ) (c : I → ℝ) (p : X → ℝ) (x : X)
    (hcross : ∑ i, max 0 (av p (f i) - c i) * (f i x - c i) ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    loss f c (tilt p x t) ≤ (1-t)^2 * loss f c p + t^2 * ∑ i, (f i x - c i)^2 := by
  let w (i : I) := max 0 (av p (f i) - c i)
  let a (i : I) := f i x - c i
  calc
    _ ≤ ∑ i, ((1-t)^2 * (w i)^2 + t^2 * (a i)^2 +
        2*(1-t)*t * (w i * a i)) := by
      refine sum_le_sum (fun i _ => ?_)
      rw [av_tilt, show (1-t) * av p (f i) + t * f i x - c i =
        (1-t)*(av p (f i)-c i) + t * a i by unfold a; ring]
      refine (clip_square _ _ ht').trans_eq ?_
      change ((1-t)*w i + t*a i)^2 = _
      ring
    _ = (1-t)^2 * loss f c p + t^2 * (∑ i, (a i)^2) +
        2*(1-t)*t * ∑ i, w i * a i := by
      simp only [sum_add_distrib, ← mul_sum]
      rfl
    _ ≤ _ := add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg
        (mul_nonneg (by norm_num) (sub_nonneg.mpr ht')) ht) hcross)

/-- A finite minimax alternative. If some constraint is violated, the vector of
positive violations supplies the distribution used for the separating test. -/
theorem minimax (r : X → ℝ) (R : ℝ) (f : I → X → ℝ) (c : I → ℝ)
    (init : ∃ x, r x ≤ R)
    (step : ∀ (w : I → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      ∃ x, r x ≤ R ∧ (∑ i, w i * f i x) ≤ ∑ i, w i * c i) :
    ∃ p ∈ admissible r R, ∀ i, av p (f i) ≤ c i := by
  obtain ⟨z,hz⟩ := init
  have hne : (admissible r R).Nonempty :=
    ⟨atom z,atom_nonneg z,sum_atom z,(av_atom z r).le.trans hz⟩
  obtain ⟨p,hp,hmin⟩ := (compact_admissible r R).exists_isMinOn hne
    (cont_loss f c).continuousOn
  refine ⟨p,hp,fun i => ?_⟩
  by_contra! hi
  let w (j : I) := max 0 (av p (f j) - c j)
  have hw (j : I) : 0 ≤ w j := le_max_left _ _
  have hwi : 0 < w i := (sub_pos.mpr hi).trans_le (le_max_right _ _)
  let W := ∑ j, w j
  have hW : 0 < W := sum_pos' (fun j _ => hw j) ⟨i,mem_univ _,hwi⟩
  obtain ⟨x,hx,hstep⟩ := step (fun j => W⁻¹ * w j)
    (fun j => mul_nonneg (inv_pos.mpr hW).le (hw j))
    (by rw [← mul_sum]; exact inv_mul_cancel₀ hW.ne')
  have hcross : ∑ j, w j * (f j x - c j) ≤ 0 := by
    simp only [mul_assoc,← mul_sum] at hstep
    simp only [mul_sub,sum_sub_distrib]
    exact sub_nonpos.mpr (le_of_mul_le_mul_left hstep (inv_pos.mpr hW))
  let L := loss f c p
  have hL : 0 < L := sum_pos' (fun j _ => sq_nonneg (w j))
    ⟨i,mem_univ _,pow_pos hwi 2⟩
  let E := ∑ j, (f j x - c j)^2
  have hE : 0 ≤ E := sum_nonneg (fun j _ => sq_nonneg _)
  have hD := add_pos_of_pos_of_nonneg hL hE
  let t := L/(L+E)
  have ht : 0 < t := div_pos hL hD
  have ht' : t ≤ 1 := (div_le_one hD).mpr (le_add_of_nonneg_right hE)
  have hte : t*(L+E) = L := div_mul_cancel₀ L hD.ne'
  have hlt : (1-t)^2 * L + t^2 * E < L := by
    linarith only [congrArg (fun a : ℝ => t*a) hte, mul_pos ht hL]
  have hm : L ≤ loss f c (tilt p x t) := hmin (tilt_mem hp hx ht.le ht')
  exact hlt.not_ge (hm.trans (loss_tilt_bound f c p x hcross ht.le ht'))

end UnivOrder
end Dense50
