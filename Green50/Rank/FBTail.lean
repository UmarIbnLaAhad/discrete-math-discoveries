module

public import FBInfoChain
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
open Finset Real
namespace Sharp.FB

/-! One test on the output is enough to amplify simultaneous concentration.
All statements are for finite laws, in natural logarithms. -/

variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]

def event (p : X → ℝ) (A : X → Bool) : ℝ := push A p true

lemma event_nonneg {p : X → ℝ} (hp : Law p) (A : X → Bool) :
    0 ≤ event p A := (hp.pushforward A).1 true

lemma event_eq (p : X → ℝ) (A : X → Bool) :
    event p A = ∑ x, p x * if A x then 1 else 0 := by
  simp [event,push,mul_ite]

lemma event_push [DecidableEq Z] (p : X → ℝ) (f : X → Z) (C : Z → Bool) :
    event (push f p) C = ∑ x, p x * if C (f x) then 1 else 0 := by
  rw [event_eq,pushed_expectation]

lemma information_le [DecidableEq X] {w : J → ℝ} {r : J → X → ℝ}
    (hw : Law w) (hr : ∀ j, Law (r j)) :
    info w r ≤ H w := by
  have h : H (mixture w r) ≤ H (joint w r) := by
    rw [← push_joint_right]
    classical
    have h := H_coarsen (hw.jointLaw hr) id Prod.snd
      (fun x y _ _ e => congrArg Prod.snd (show x = y from e))
    rwa [push_id'] at h
  rw [H_joint w hr] at h
  unfold info
  linarith

private lemma log_test {p s t : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s)
    (sup : 0 < p → 0 < s) :
    p*t ≤ p*(-log s) - -(p*log p) + (s*exp t - p) := by
  rcases hp.eq_or_lt with he | he
  · simpa only [← he,zero_mul,neg_zero,sub_zero,zero_add] using
      (mul_nonneg hs (exp_pos t).le)
  have Hs := sup he
  have v := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < s*exp t/p by positivity)) he.le
  rw [log_div (by positivity) he.ne',log_mul Hs.ne' (exp_pos _).ne',log_exp,
    mul_sub p (_ / _) 1, mul_div_cancel₀ _ he.ne'] at v
  linarith

private lemma test_gain {p s : X → ℝ} {b : ℝ}
    (hp : Law p) (hs : Law s) (sub : ∀ x, 0 < p x → 0 < s x)
    (E : X → Bool) (hb : 0 < b) (small : event s E ≤ b) :
    event p E * (-log b) - 1 ≤ (∑ x, p x * (-log (s x))) - H p := by
  let t (x : X) := if E x then -log b else 0
  have l : ∑ x, p x*t x = event p E * (-log b) := by
    rw [event_eq,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    cases he : E x <;> simp [t,he]
  have g : ∑ x, s x * exp (t x) ≤ 2 := by
    calc
      _ ≤ ∑ x, (s x + (if E x then s x else 0)/b) := by
        apply sum_le_sum
        intro x _
        cases h : E x
        · simp [t,h]
        · simp only [t,h,↓reduceIte,exp_neg,exp_log hb,← div_eq_mul_inv]
          exact le_add_of_nonneg_left (hs.1 x)
      _ ≤ 2 := by
        rw [sum_add_distrib,hs.2,← sum_div]
        change 1 + event s E/b ≤ 2
        linarith only [div_le_one_of_le₀ small hb.le]
  have h := sum_le_sum (s:=univ) (fun x _ =>
    log_test (t:=t x) (hp.1 x) (hs.1 x) (sub x))
  rw [l,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,hp.2] at h
  unfold H
  linarith

/-- A tilted exponential test for a rare output event on a selected row
of an arbitrary finite channel. -/
theorem info_test {w : J → ℝ} {r : J → X → ℝ} (hw : Law w) (hr : ∀ j, Law (r j))
    (i : J) (hi : 0 < w i) (E : X → Bool) {b : ℝ}
    (hb : 0 < b) (small : event (mixture w r) E ≤ b) :
    w i * (event (r i) E * (-log b) - 1) ≤ info w r := by
  classical
  let s := mixture w r
  let t (j : J) := (∑ x, r j x * (-log (s x))) - H (r j)
  have hs : Law s := hw.mix hr
  have eq : info w r = ∑ j, w j * t j := by
    simp only [info,t,mul_sub,sum_sub_distrib]
    rw [H_log]
    simp only [s,mixture,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm (f:=fun j x => w j * (r j x * -log (∑ i, w i * r i x)))]
  have sub (j : J) (hj : 0 < w j) (x : X) (hx : 0 < r j x) : 0 < s x := by
    apply (mul_pos hj hx).trans_le
    exact single_le_sum (f:=fun i => w i * r i x)
      (fun i _ => mul_nonneg (hw.1 _) ((hr i).1 _)) (mem_univ j)
  have pos (j : J) (_ : j ∈ univ) : 0 ≤ w j * t j := by
    rcases (hw.1 j).eq_or_lt with he | he
    · rw [← he,zero_mul]
    exact mul_nonneg he.le (sub_nonneg.mpr (H_relative (hr j) hs (sub j he)))
  rw [eq]
  exact (mul_le_mul_of_nonneg_left (test_gain (hr i) hs (sub i hi) E hb small) hi.le).trans
    (single_le_sum pos (mem_univ _))


private theorem H_Bool {w : Bool → ℝ} (hw : Law w) : H w = binaryH (w true) := by
  have h := hw.2
  rw [Fintype.sum_bool] at h
  rw [H_negMulLog,Fintype.sum_bool,show w false = 1-w true by linarith]
  rfl

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- Conditioning by a finite-valued label. -/
theorem by_label (p : X → ℝ) (hp : Law p) (lab : X → Bool) :
    ∃ t : Bool → X → ℝ, (∀ i, Law (t i)) ∧ mixture (push lab p) t = p ∧
      ∀ x, 0 < event p lab → 0 < t true x → lab x = true := by
  let g (x : X) := (lab x,x)
  obtain ⟨t,ht,he⟩ := disintegrate (hp.pushforward g)
  have h : push Prod.fst (push g p) = push lab p := push_comp Prod.fst g p
  rw [h] at he
  refine ⟨t,ht,?_,?_⟩
  · rw [← push_joint_right,he,push_comp]
    exact push_id' p
  · intro x hw hx
    have hz : 0 < joint (push lab p) t (true,x) := mul_pos hw hx
    rw [he] at hz
    obtain ⟨y,_,e⟩ := (push_pos_iff hp g _).mp hz
    have heq : y=x := congrArg Prod.snd e
    subst y
    exact congrArg Prod.fst e

theorem event_upper {p : X → ℝ} {q : Y → ℝ} {r : X × Y → ℝ} (hr : Coupling p q r)
    (f : X × Y → Z) (A : X → Bool) (B : Y → Bool) (E : Z → Bool)
    (cover : ∀ x y, E (f (x,y)) = true → A x = true ∨ B y = true) :
    event (push f r) E ≤ event p A + event q B := by
  rw [← hr.left,← hr.right,event_push,event_push,event_push,← sum_add_distrib]
  apply sum_le_sum
  rintro ⟨x,y⟩ _
  have h := hr.law.1 (x,y)
  have hu := cover x y
  cases hx : A x <;> cases hy : B y <;> cases he : E (f (x,y)) <;>
    simp [hx,hy,he] at hu ⊢ <;> linarith

theorem event_lower {p : X → ℝ} {q : Y → ℝ} {r : X × Y → ℝ} (hr : Coupling p q r)
    (f : X × Y → Z) (B : Y → Bool) (E : Z → Bool)
    (force : ∀ x y, 0 < p x → B y = false → E (f (x,y)) = true) :
    1 - event q B ≤ event (push f r) E := by
  rw [← hr.right,event_push,event_push,sub_le_iff_le_add,← sum_add_distrib]
  apply hr.law.2.ge.trans
  apply sum_le_sum
  rintro ⟨x,y⟩ _
  have h := hr.law.1 (x,y)
  rcases h.eq_or_lt with hh|hh
  · simp [← hh]
  have hx : 0 < p x := by
    rw [← hr.left]
    exact hh.trans_le (le_push_self hr.law Prod.fst (x,y))
  cases hy : B y
  · simp [force x y hx hy]
  · cases E (f (x,y)) <;> simp [hh.le]

/-- The rare-event inequality before choosing any particular numerical tail. -/
theorem event_bound {f : X × Y → Z} {p : X → ℝ} {q : Y → ℝ} {θ b : ℝ}
    (h : Minimizer f p q θ) (ht : 0 ≤ θ)
    (A F : X → Bool) (B : Y → Bool) (E : Z → Bool)
    (cover : ∀ x y, E (f (x,y)) = true → A x = true ∨ B y = true)
    (force : ∀ x y, F x = true → B y = false → E (f (x,y)) = true)
    (hb : 0 < b) (hb' : b ≤ 1) (small : event p A + event q B ≤ b) :
    event p F * ((1-b)*(-log b)-1) ≤ (1/2+θ)*binaryH (event p F) := by
  have hw := h.left.pushforward F
  have hu : 0 ≤ 1/2+θ := by linarith
  rcases (event_nonneg h.left F).eq_or_lt with hz|hz
  · simp [← hz,binaryH]
  obtain ⟨t,ht',hp,only⟩ := by_label p h.left F
  obtain ⟨r,hr,_,le⟩ := exists_information_retained h hw t ht' hp
  have hr' : Coupling p q (mixture (push F p) r) := by
    have hc := mix_couples (p:=t) (q:=fun _ => q) hw hr
    rw [hp,mix_const hw] at hc
    exact hc
  have hlow := event_lower (hr true) f B E (fun x y hx => force x y (only x hz hx))
  have hhigh := (event_upper hr' f A B E cover).trans small
  rw [push_mixture] at hhigh
  have hbb : 1-b ≤ event (push f (r true)) E := by
    linarith only [small,event_nonneg h.left A,hlow]
  have hx := info_test hw (fun i => (hr i).law.pushforward f) true hz E hb hhigh
  have hn := neg_nonneg.mpr (log_nonpos hb.le hb')
  have out := (hx.trans le).trans (mul_le_mul_of_nonneg_left (information_le hw ht') hu)
  rw [H_Bool hw] at out
  exact (mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_right hbb hn) (le_refl (1:ℝ))) hz.le).trans out


private theorem half_step {a b θ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1/(2:ℝ)^20) (th : 0 ≤ θ) (th' : θ ≤ 1/100)
    (bd : a * ((1-b)*(-log b)-1) ≤ (1/2+θ)*binaryH a) :
    2*a ≤ b^(3/2:ℝ) := by
  rcases ha.eq_or_lt with he | he
  · rw [← he, mul_zero]
    exact Real.rpow_nonneg hb.le _
  have hb1 : b ≤ 1/100 := by norm_num at hb'; linarith
  have hb2 := log_le_log hb hb'
  rw [one_div,log_inv,log_pow] at hb2
  norm_num at hb2
  have hb3 : log b ≤ -10 := by linarith only [hb2,log_two_lower]
  have hd : (1-b)*(-log b)-1 ≤ (1/2+θ)*(1-log a) := by
    apply le_of_mul_le_mul_left _ he
    apply (bd.trans (mul_le_mul_of_nonneg_left (binaryH_upper ha ha') (by linarith))).trans_eq
    ring
  have la := log_nonpos ha ha'
  have t1 := mul_le_mul_of_nonneg_right hb1 (show 0 ≤ -log b by linarith)
  have t2 := mul_le_mul_of_nonneg_right th' (show 0 ≤ 1-log a by linarith)
  have t3 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  apply (log_le_log_iff (by positivity : (0:ℝ) < 2*a) (rpow_pos_of_pos hb _)).mp
  rw [log_mul (by norm_num) he.ne',log_rpow hb]
  linarith only [hd,hb3,t1,t2,t3]

omit [DecidableEq X] in
lemma event_mono {p : X → ℝ} (hp : Law p) {A B : X → Bool}
    (inc : ∀ x, A x = true → B x = true) :
    event p A ≤ event p B := by
  rw [event_eq,event_eq]
  apply sum_le_sum
  intro x _
  have h := inc x
  cases hA : A x <;> cases hB : B x <;> simp [hA,hB,hp.1 x] at h ⊢

/-- Simultaneous concentration. Each indicator E is tested against the
sum. In a translation-invariant seminorm these are the events outside
radii r (A,B), 2r (E) and 3r (F,G) about the respective centres. -/
theorem tail_contraction {f : X × Y → Z} {p : X → ℝ} {q : Y → ℝ} {θ : ℝ}
    (h : Minimizer f p q θ) (ht : 0 ≤ θ) (ht' : θ ≤ 1/100)
    (A F : X → Bool) (B G : Y → Bool) (E : Z → Bool)
    (cover : ∀ x y, E (f (x,y)) = true → A x = true ∨ B y = true)
    (forceX : ∀ x y, F x = true → B y = false → E (f (x,y)) = true)
    (forceY : ∀ x y, G y = true → A x = false → E (f (x,y)) = true)
    (fx : ∀ x, F x = true → A x = true) (gy : ∀ y, G y = true → B y = true)
    (small : event p A + event q B ≤ 1/(2:ℝ)^20) :
    event p F + event q G ≤ (event p A + event q B)^(3/2:ℝ) := by
  have lb := add_nonneg (event_nonneg h.left A) (event_nonneg h.right B)
  rcases lb.eq_or_lt with he | he
  · exact (add_le_add (event_mono h.left fx) (event_mono h.right gy)).trans
      (he.ge.trans (rpow_nonneg lb _))
  have ub : event p A + event q B ≤ 1 := by linarith only [small]
  have x := half_step (event_nonneg h.left F) ((h.left.pushforward F).le_one true)
    he small ht ht' (event_bound h ht A F B E cover forceX he ub le_rfl)
  have y := half_step (event_nonneg h.right G) ((h.right.pushforward G).le_one true)
    he small ht ht' (event_bound h.swap ht B G A E
      (fun y x e => (cover x y e).symm) (fun y x => forceY x y) he ub (le_of_eq (add_comm _ _)))
  linarith only [x,y]

end Sharp.FB

#print axioms Sharp.FB.info_test
#print axioms Sharp.FB.event_bound
#print axioms Sharp.FB.tail_contraction
