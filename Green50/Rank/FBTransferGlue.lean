module

public import FBTail
public import FBInfoDouble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open Finset Real
namespace Sharp.FB

variable {X Y Z J I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J] [Fintype I]

/-- Mutual information of two finite variables with their laws displayed. -/
def MI (w : J → ℝ) (q : Y → ℝ) (r : J × Y → ℝ) : ℝ := H w + H q - H r

theorem event_mix (w : I → ℝ) (s : I → X → ℝ) (E : X → Bool) :
    event (mixture w s) E = ∑ i, w i * event (s i) E := by
  unfold event
  rw [push_mixture]
  rfl

theorem event_joint (w : I → ℝ) (s : I → X → ℝ) (E : I × X → Bool) :
    event (joint w s) E = ∑ i, w i * event (s i) (fun x => E (i,x)) := by
  unfold event
  rw [push_joint]
  rfl

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq J] [DecidableEq I]

omit [DecidableEq X] in
theorem event_comp (p : X → ℝ) (f : X → Y) (E : Y → Bool) :
    event (push f p) E = event p (E ∘ f) := by
  rw [event_push,event_eq]
  rfl

omit [DecidableEq J] [DecidableEq Y] in
theorem mutual_joint {w : J → ℝ} {q : Y → ℝ} {s : J → Y → ℝ}
    (hs : ∀ j, Law (s j)) (e : mixture w s = q) :
    MI w q (joint w s) = info w s := by
  simp only [MI,H_joint w hs,info,e]
  ring

theorem mutual_swap (w : J → ℝ) (q : Y → ℝ) (r : J × Y → ℝ) :
    MI q w (push Prod.swap r) = MI w q r := by
  simp only [MI,H_push_inj Prod.swap Prod.swap_injective]
  ring

theorem Coupling.disintegration {w : J → ℝ} {q : Y → ℝ} {r : J × Y → ℝ}
    (hr : Coupling w q r) :
    ∃ s : J → Y → ℝ, (∀ j, Law (s j)) ∧ joint w s = r ∧ mixture w s = q := by
  obtain ⟨s,hs,he⟩ := disintegrate hr.law
  rw [hr.left] at he
  exact ⟨s,hs,he,by rw [← push_joint_right,he,hr.right]⟩

omit [DecidableEq Z] in
private theorem resampled_law (w : Z → ℝ) (s : Z → J → ℝ) (t : Z → Y → ℝ) :
    push (fun x : (Z × Y) × J => (x.1.2,x.2))
      (joint (joint w t) (fun a => s a.1)) =
    push Prod.swap (mixture w (fun z => independent (s z) (t z))) := by
  let e : ((Z × Y) × J) ≃ (Z × J × Y) :=
    ⟨fun a => (a.1.1,a.2,a.1.2),fun a => ((a.1,a.2.2),a.2.1),
      fun _ => rfl,fun _ => rfl⟩
  rw [← push_joint_right, push_comp]
  apply push_relabel _ _ _ _ e
  · intro a
    change w a.1.1 * t a.1.1 a.1.2 * s a.1.1 a.2 =
      w a.1.1 * (s a.1.1 a.2 * t a.1.1 a.1.2)
    ring
  · intro a
    rfl

/-- Join two laws on (Z,J) and (Z,Y) by making J and Y conditionally
independent given Z. The information cannot increase. The error event on
(J,Y) is bounded by the sum of its two covering events. -/
theorem resample {w : Z → ℝ} {p : J → ℝ} {q : Y → ℝ} (hw : Law w)
    {u : Z × J → ℝ} {v : Z × Y → ℝ} (hu : Coupling w p u) (hv : Coupling w q v)
    (A : Z × J → Bool) (B : Z × Y → Bool) (E : J × Y → Bool)
    (cover : ∀ z j y, E (j,y) = true → A (z,j) = true ∨ B (z,y) = true) :
    ∃ r : J × Y → ℝ, Coupling p q r ∧ MI p q r ≤ MI w p u ∧
      event r E ≤ event u A + event v B := by
  obtain ⟨s,hs,es,hp⟩ := hu.disintegration
  obtain ⟨t,ht,et,hq⟩ := hv.disintegration
  let r := mixture w (fun z => independent (s z) (t z))
  have h : Coupling p q r := by
    rw [← hp,← hq]
    exact mix_couples hw (fun z => independent_couples (hs z) (ht z))
  refine ⟨r,h,?_,?_⟩
  · have hc := joint_coarse hv.law (r:=fun a => s a.1) (fun a => hs a.1)
      Prod.snd (fun _ => id)
    have hsum : ∑ a, v a * H (s a.1) = ∑ z, w z * H (s z) := by
      rw [← pushed_expectation Prod.fst v (fun z => H (s z)),hv.left]
    simp only [push_id',id_eq] at hc
    rw [hsum,hv.right,← et,resampled_law,
      H_push_inj Prod.swap Prod.swap_injective] at hc
    change H q + (∑ z, w z * H (s z)) ≤ H r at hc
    rw [← es,mutual_joint hs hp,MI,info,hp]
    linarith only [hc]
  · rw [← es,← et,event_joint,event_joint,← sum_add_distrib]
    unfold r
    rw [event_mix]
    apply sum_le_sum
    intro z _
    rw [← mul_add]
    have he := event_upper (independent_couples (hs z) (ht z)) id
      (fun j => A (z,j)) (fun y => B (z,y)) E (cover z)
    rw [push_id'] at he
    exact mul_le_mul_of_nonneg_left he (hw.1 z)

end Sharp.FB

#print axioms Sharp.FB.resample

