module
public import FBInfoStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open Finset Real
namespace Sharp.FB
variable {X Y Z I J K W : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J] [Fintype K] [Fintype W]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq W]

omit [DecidableEq X] [DecidableEq Y] [Fintype Z] in
theorem push_relabel (p : X → ℝ) (q : Y → ℝ) (f : X → Z) (g : Y → Z)
    (e : X ≃ Y) (h : ∀ x, p x = q (e x)) (hg : ∀ x, f x = g (e x)) :
    push f p = push g q := by
  funext z
  apply Fintype.sum_equiv e
  intro x
  rw [h,hg]

theorem push_swap_independent (p : X → ℝ) (q : Y → ℝ) :
    push Prod.swap (independent p q) = independent q p := by
  funext a
  classical
  have hsym (b : X × Y) : b.swap = a ↔ b = a.swap := by
    simp [Prod.ext_iff, and_comm]
  simp only [push,hsym,Fintype.sum_ite_eq',independent]
  exact mul_comm _ _

omit [DecidableEq X] [Fintype Z] in
theorem independent_push_left (p : X → ℝ) (q : Y → ℝ) (f : X → Z) :
    independent (push f p) q =
      push (fun a : X × Y => (f a.1,a.2)) (independent p q) := by
  funext a
  simp only [independent, push, Fintype.sum_prod_type, Prod.ext_iff, sum_mul, ite_mul,
    zero_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases he : f x = a.1 <;> simp [he]

omit [DecidableEq Y] [Fintype Z] in
theorem independent_push_right (p : X → ℝ) (q : Y → ℝ) (f : Y → Z) :
    independent p (push f q) =
      push (fun a : X × Y => (a.1,f a.2)) (independent p q) := by
  funext a
  simp only [independent, push, Fintype.sum_prod_type_right, Prod.ext_iff, mul_sum, mul_ite,
    mul_zero]
  refine sum_congr rfl fun y _ => ?_
  by_cases he : f y = a.2 <;> simp [he]

/-- Passing a label through an independent channel cannot increase its
information about the second coordinate of the input law. -/
theorem data_processing {r : I × J → ℝ} {s : X → ℝ} (hr : Law r) (hs : Law s)
    (g : I × X → W) :
    H (push g (independent (push Prod.fst r) s)) + H r ≤
      H (push Prod.fst r) +
      H (push (fun a : (I × J) × X => (g (a.1.1,a.2),a.1.2)) (independent r s)) := by
  let u := push Prod.fst r
  have hu : Law u := hr.pushforward _
  obtain ⟨t,ht,hj⟩ := disintegrate hr
  change joint u t = r at hj
  have hco := joint_coarse (independent_couples hu hs).law
    (r:=fun a : I × X => t a.1) (fun i => ht _) g (fun _ => id)
  simp only [push_id',id_eq] at hco
  have hrow :
      ∑ a, independent u s a * H (t a.1) = ∑ i, u i * H (t i) := by
    rw [← pushed_expectation Prod.fst (independent u s) (fun i => H (t i)),
      (independent_couples hu hs).left]
  rw [hrow] at hco
  have h₁ : push (fun a : (I × X) × J => (g a.1,a.2))
      (joint (independent u s) (fun a => t a.1)) =
      push (fun a : (I × J) × X => (g (a.1.1,a.2),a.1.2)) (independent r s) := by
    rw [← hj]
    let e : ((I × X) × J) ≃ (I × J) × X :=
      ⟨fun a => ((a.1.1,a.2),a.1.2),fun a => ((a.1.1,a.2),a.1.2),
        fun _ => rfl, fun _ => rfl⟩
    apply push_relabel _ _ _ _ e
    · intro a
      change u a.1.1 * s a.1.2 * t a.1.1 a.2 = u a.1.1 * t a.1.1 a.2 * s a.1.2
      ring
    · intro a
      rfl
  rw [h₁] at hco
  have he := H_joint u ht
  rw [hj] at he
  change H (push g (independent u s)) + H r ≤ H u + _
  linarith only [hco,he]

theorem H_push_le {p : X → ℝ} (hp : Law p) (f : X → Y) :
    H (push f p) ≤ H p := by
  simpa only [push_id'] using H_coarsen hp id f (fun _ _ _ _ h => congrArg f h)

/-- Entropic Plünnecke inequality H(X+X') ≤ 2 H(X+Y) − H(Y).
The tables encode the two ways of adding a triple. -/
theorem convolution_doubling {p : X → ℝ} {q : Y → ℝ} (hp : Law p) (hq : Law q)
    (f : X × Y → Z) (g : Z × X → W) (h : X × X → I) (k : I × Y → W)
    (hf : ∀ x, Function.Injective fun y => f (x,y))
    (hk : ∀ y, Function.Injective fun i => k (i,y))
    (assoc : ∀ x y t, g (f (x,y),t) = k (h (x,t),y))
    (sym : ∀ x t, h (x,t) = h (t,x)) :
    H (push h (independent p p)) ≤ 2 * H (push f (independent p q)) - H q := by
  let b := independent p q
  let l : X × Y → Z × X := fun a => (f a,a.1)
  have hb : Law b := (independent_couples hp hq).law
  have hs : Law (push f b) := hb.pushforward _
  have hl : Function.Injective l := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ he
    have ex : x = x' := congrArg Prod.snd he
    subst x'
    have ey : y = y' := hf x (congrArg Prod.fst he)
    rw [ey]
  have e₁ : push Prod.fst (push l b) = push f b := push_comp Prod.fst l b
  have up := data_processing (hb.pushforward l) hp g
  rw [e₁,H_push_inj l hl b] at up
  have eb : H b = H p + H q := H_independent _ _ hp hq
  rw [eb] at up
  let c : Z × X → W × X := fun a => (g a,a.2)
  have e₂ : push (fun a : (Z × X) × X => (g (a.1.1,a.2),a.1.2))
        (independent (push l b) p) = push c (independent (push f b) p) := by
    rw [independent_push_left,independent_push_left,push_comp,push_comp]
    let e : ((X × Y) × X) ≃ (X × Y) × X :=
      ⟨fun a => ((a.2,a.1.2),a.1.1),fun a => ((a.2,a.1.2),a.1.1),
        fun _ => rfl,fun _ => rfl⟩
    apply push_relabel _ _ _ _ e
    · intro a
      simp only [e,b,independent,Equiv.coe_fn_mk]
      ring
    · rintro ⟨⟨x,y⟩,t⟩
      change (g (f (x,y),t),x) = (g (f (t,y),x),x)
      rw [assoc,assoc,sym x t]
  rw [e₂] at up
  have ub := H_push_le (independent_couples hs hp).law c
  rw [H_independent _ _ hs hp] at ub
  have e₃ : push g (independent (push f b) p) =
        push k (independent (push h (independent p p)) q) := by
    rw [independent_push_left,independent_push_left,push_comp,push_comp]
    let e : ((X × Y) × X) ≃ (X × X) × Y :=
      ⟨fun a => ((a.1.1,a.2),a.1.2),fun a => ((a.1.1,a.2),a.1.2),
        fun _ => rfl,fun _ => rfl⟩
    apply push_relabel _ _ _ _ e
    · intro a
      simp only [e,b,independent,Equiv.coe_fn_mk]
      ring
    · rintro ⟨⟨x,y⟩,t⟩
      exact assoc x y t
  have low := H_independent_ge_left ((independent_couples hp hp).law.pushforward h) hq k hk
  rw [← e₃] at low
  change _ ≤ 2 * H (push f b) - H q
  linarith only [ub,up,low]

end Sharp.FB

#print axioms Sharp.FB.data_processing
#print axioms Sharp.FB.convolution_doubling

