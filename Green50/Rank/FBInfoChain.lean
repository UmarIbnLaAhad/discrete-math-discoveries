module

public import FBInfoAtom
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open Finset Real
namespace Sharp.FB

variable {X Y Z I J K R S : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype I] [Fintype J] [Fintype K] [Fintype R] [Fintype S]

/-- Sample i with law w, then sample x with conditional law r i. -/
def joint (w : I → ℝ) (r : I → X → ℝ) (a : I × X) : ℝ := w a.1 * r a.1 a.2

theorem Law.jointLaw {w : I → ℝ} (hw : Law w) {r : I → X → ℝ} (hr : ∀ i, Law (r i)) :
    Law (joint w r) := by
  refine ⟨fun a => mul_nonneg (hw.1 _) ((hr _).1 _),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [joint,← mul_sum,(hr _).2,mul_one,hw.2]

theorem Law.positive_point {p : I → ℝ} (hp : Law p) :
    ∃ i, 0 < p i := by
  by_contra! h
  have hx := sum_nonpos (s:=univ) (fun i _ => h i)
  rw [hp.2] at hx
  exact zero_lt_one.not_ge hx

theorem H_joint (w : I → ℝ) {r : I → X → ℝ} (hr : ∀ i, Law (r i)) :
    H (joint w r) = H w + ∑ i, w i * H (r i) := by
  rw [H_negMulLog,Fintype.sum_prod_type]
  simp only [joint,negMulLog_mul,sum_add_distrib,← sum_mul,← mul_sum,(hr _).2,one_mul,H_negMulLog]

theorem H_independent (p : X → ℝ) (q : Y → ℝ) (hp : Law p) (hq : Law q) :
    H (independent p q) = H p + H q := by
  have he := H_joint p (r:=fun _ => q) (fun _ => hq)
  rw [← sum_mul,hp.2,one_mul] at he
  exact he

theorem push_joint_left [DecidableEq I] (w : I → ℝ) {r : I → X → ℝ} (hr : ∀ i, Law (r i)) :
    push Prod.fst (joint w r) = w := by
  funext i
  simp only [push, joint, Fintype.sum_prod_type_right, Fintype.sum_ite_eq',← mul_sum,
    (hr _).2,mul_one]

theorem push_fst_formula [DecidableEq I] (r : I × X → ℝ) (i : I) :
    push Prod.fst r i = ∑ x, r (i,x) := by
  simp only [push, Fintype.sum_prod_type_right, Fintype.sum_ite_eq']

theorem push_joint_right [DecidableEq X] (w : I → ℝ) (r : I → X → ℝ) :
    push Prod.snd (joint w r) = mixture w r := by
  funext x
  simp only [push, joint, mixture, Fintype.sum_prod_type,Fintype.sum_ite_eq']

theorem disintegrate [DecidableEq I] [DecidableEq X] {r : I × X → ℝ} (hr : Law r) :
    ∃ t : I → X → ℝ, (∀ i, Law (t i)) ∧ joint (push Prod.fst r) t = r := by
  choose t ht he using fun i =>
    scaled_law (hr.pushforward Prod.snd) (fun x => r (i,x)) (fun x => hr.1 (i,x))
  refine ⟨t,ht,?_⟩
  funext a
  simpa only [joint,push_fst_formula] using he a.1 a.2

theorem H_subadd [DecidableEq I] [DecidableEq X] {r : I × X → ℝ} (hr : Law r) :
    H r ≤ H (push Prod.fst r) + H (push Prod.snd r) := by
  obtain ⟨t,ht,he⟩ := disintegrate hr
  have h₀ := H_mixture (hr.pushforward Prod.fst) ht
  rw [← push_joint_right, he] at h₀
  have h := H_joint (push Prod.fst r) ht
  rw [he] at h
  exact h.le.trans (add_le_add le_rfl h₀)

theorem joint_expect (w : I → ℝ) (r : I → X → ℝ) (f : I × X → ℝ) :
    ∑ a, joint w r a * f a = ∑ i, w i * ∑ x, r i x * f (i,x) := by
  rw [Fintype.sum_prod_type]
  simp only [joint, mul_sum, mul_assoc]

theorem H_log (p : X → ℝ) : H p = ∑ x, p x * (-log (p x)) := by
  simp only [H, mul_neg]

theorem H_relative {p q : X → ℝ} (hp : Law p) (hq : Law q)
    (h : ∀ x, 0 < p x → 0 < q x) :
    H p ≤ ∑ x, p x * (-log (q x)) := by
  have ht (x : X) : p x * (-log (p x)) ≤ p x * (-log (q x)) + (q x - p x) := by
    rcases (hp.1 x).eq_or_lt with he | he
    · simpa [← he] using hq.1 x
    have hy := h x he
    have hd := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hy he)) he.le
    rw [log_div hy.ne' he.ne',sub_mul (_ / _) 1,div_mul_cancel₀ _ he.ne'] at hd
    linarith
  rw [H_log]
  have hb := sum_le_sum (s:=univ) (fun x _ => ht x)
  rwa [sum_add_distrib,sum_sub_distrib,hp.2,hq.2,sub_self,add_zero] at hb

omit [Fintype Y] in
theorem le_push_self [DecidableEq Y] {p : X → ℝ} (hp : Law p) (f : X → Y) (x : X) :
    p x ≤ push f p (f x) := by
  have hn (i : X) (_ : i ∈ univ) : (0:ℝ) ≤ if f i = f x then p i else 0 :=
    ite_nonneg (hp.1 i) le_rfl
  simpa only [↓reduceIte,push] using single_le_sum hn (mem_univ x)

theorem H_coarsen [DecidableEq Y] [DecidableEq Z] {p : X → ℝ} (hp : Law p)
    (f : X → Y) (g : X → Z)
    (hg : ∀ x y, 0 < p x → 0 < p y → f x = f y → g x = g y) :
    H (push g p) ≤ H (push f p) := by
  rw [H_push,H_push]
  refine sum_le_sum fun x _ => ?_
  rcases (hp.1 x).eq_or_lt with he | he
  · simp [← he]
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_left _ he.le
  apply log_le_log (he.trans_le (le_push_self hp f x))
  apply sum_le_sum
  intro y _
  by_cases h : f y = f x
  · rcases (hp.1 y).eq_or_lt with h' | h'
    · simp [← h']
    · simp [h,hg y x h' he h]
  · simp only [ite_eq_right h]
    exact ite_nonneg (hp.1 y) le_rfl

theorem H_same [DecidableEq Y] [DecidableEq Z] {p : X → ℝ} (hp : Law p)
    (f : X → Y) (g : X → Z)
    (hg : ∀ x y, 0 < p x → 0 < p y → (f x = f y ↔ g x = g y)) :
    H (push f p) = H (push g p) := by
  exact le_antisymm
    (H_coarsen hp g f fun x y hx hy => (hg x y hx hy).mpr)
    (H_coarsen hp f g fun x y hx hy => (hg x y hx hy).mp)

omit [Fintype Y] in
theorem push_pos_iff [DecidableEq Y] {p : X → ℝ} (hp : Law p) (f : X → Y) (y : Y) :
    0 < push f p y ↔ ∃ x, 0 < p x ∧ f x = y := by
  constructor
  · intro hy
    by_contra hn
    refine hy.not_ge (sum_nonpos (fun x _ => ?_))
    by_cases h : f x = y
    · rw [ite_eq_left h]
      exact le_of_not_gt (fun hx => hn ⟨x,hx,h⟩)
    · simp [h]
  · rintro ⟨x,hx,rfl⟩
    exact hx.trans_le (le_push_self hp f x)

theorem contribution [DecidableEq Z] {p : X → ℝ} (hp : Law p) (f : X → Z)
    {q : Z → ℝ} (hq : Law q) (hi : ∀ x, 0 < p x → 0 < q (f x)) :
    H (push f p) ≤ ∑ x, p x * (-log (q (f x))) := by
  have hh (z) (hz : 0 < push f p z) : 0 < q z := by
    obtain ⟨x,hx,rfl⟩ := (push_pos_iff hp f z).mp hz
    exact hi x hx
  exact (H_relative (hp.pushforward f) hq hh).trans_eq
    (pushed_expectation f p (fun z => -log (q z)))

/-- Read a coarse label from the output, then condition the remaining entropy
on the full input label. The bound accounts for zero-probability fibres. -/
theorem joint_coarse [DecidableEq J] [DecidableEq Y]
    {w : I → ℝ} {r : I → X → ℝ} (hw : Law w) (hr : ∀ i, Law (r i))
    (g : I → J) (f : I → X → Y) :
    H (push g w) + (∑ i, w i * H (push (f i) (r i))) ≤
      H (push (fun a : I × X => (g a.1, f a.1 a.2)) (joint w r)) := by
  let b (a : I × X) := (g a.1, f a.1 a.2)
  let u := push b (joint w r)
  have hw' := hw.jointLaw hr
  have hu : Law u := hw'.pushforward b
  have hu₁ : push Prod.fst u = push g w := by
    classical
    unfold u
    rw [push_comp]
    change push (g ∘ Prod.fst) (joint w r) = _
    rw [← push_comp g Prod.fst, push_joint_left w hr]
  obtain ⟨t,ht,he⟩ := disintegrate hu
  let cost (a : J × Y) := -log (t a.1 a.2)
  have hs (i) : w i * H (push (f i) (r i)) ≤ w i *
      (∑ x, r i x * cost (b (i,x))) := by
    rcases (hw.1 i).eq_or_lt with hi | hi
    · simp [← hi]
    apply mul_le_mul_of_nonneg_left _ hi.le
    apply contribution (hr i) (f i) (ht (g i))
    intro x hx
    have hz : 0 < u (b (i,x)) :=
      (mul_pos hi hx).trans_le (le_push_self hw' b (i,x))
    have hz' : 0 < joint (push Prod.fst u) t (b (i,x)) := by rwa [he]
    exact pos_of_mul_pos_right hz' ((hu.pushforward Prod.fst).1 (g i))
  have hc : ∑ i, w i * ∑ x, r i x * cost (b (i,x)) =
      ∑ j, push Prod.fst u j * H (t j) := by
    calc
      _ = ∑ a, joint w r a * cost (b a) := (joint_expect w r (cost ∘ b)).symm
      _ = ∑ a, u a * cost a := (pushed_expectation b (joint w r) cost).symm
      _ = ∑ a, joint (push Prod.fst u) t a * cost a := by rw [he]
      _ = _ := by
        rw [joint_expect]
        simp only [H_log,cost]
  have hz := H_joint (push Prod.fst u) ht
  rw [he,← hc,hu₁] at hz
  exact (add_le_add le_rfl (sum_le_sum (fun i _ => hs i))).trans_eq hz.symm

omit [Fintype Y] in
theorem push_joint [DecidableEq Y] (w : I → ℝ) (r : I → X → ℝ) (f : I × X → Y) :
    push f (joint w r) = mixture w (fun i => push (fun x => f (i,x)) (r i)) := by
  funext y
  rw [push,Fintype.sum_prod_type]
  simp only [mixture,push,joint,mul_sum,mul_ite,mul_zero]

theorem H_independent_ge [DecidableEq Z] {p : X → ℝ} {q : Y → ℝ}
    (hp : Law p) (hq : Law q) (f : X × Y → Z)
    (hi : ∀ x, Function.Injective fun y => f (x,y)) :
    H q ≤ H (push f (independent p q)) := by
  have h := H_mixture hp (fun x => hq.pushforward (fun y => f (x,y)))
  have he (x) : H (push (fun y => f (x,y)) q) = H q := H_push_inj _ (hi x) _
  simp only [he, ← sum_mul, hp.2, one_mul] at h
  change H q ≤ H (push f (joint p (fun _ => q)))
  rw [push_joint]
  exact h

theorem push_id' [DecidableEq X] (p : X → ℝ) : push id p = p := by
  funext x
  exact Fintype.sum_ite_eq' _ _

theorem H_independent_ge_left [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {p : X → ℝ} {q : Y → ℝ} (hp : Law p) (hq : Law q) (f : X × Y → Z)
    (hi : ∀ y, Function.Injective fun x => f (x,y)) :
    H p ≤ H (push f (independent p q)) := by
  have h := H_independent_ge hq hp (f ∘ Prod.swap) hi
  have e : push Prod.swap (independent q p) = independent p q := by
    funext a
    have hsym (b : Y × X) : b.swap = a ↔ b = a.swap := by
      simp [Prod.ext_iff, and_comm]
    simp only [push,hsym,Fintype.sum_ite_eq',independent]
    exact mul_comm _ _
  rw [← push_comp f Prod.swap,e] at h
  exact h

theorem D_nonneg [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {p : X → ℝ} {q : Y → ℝ} (hp : Law p) (hq : Law q) (f : X × Y → Z)
    (hi : ∀ x, Function.Injective fun y => f (x,y))
    (hj : ∀ y, Function.Injective fun x => f (x,y)) :
    0 ≤ D f p q := by
  unfold D
  linarith only [(independent_couples hp hq).le_maxH f,
    H_independent_ge hp hq f hi,H_independent_ge_left hp hq f hj]

end Sharp.FB

#print axioms Sharp.FB.joint_coarse
#print axioms Sharp.FB.H_subadd

