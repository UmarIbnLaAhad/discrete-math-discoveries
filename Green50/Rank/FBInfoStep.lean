module
public import FBInfoChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open Finset Real
namespace Sharp.FB
variable {X Y U V I J A B W : Type}
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  [Fintype A] [Fintype B] [Fintype W]
  [DecidableEq X] [DecidableEq Y] [DecidableEq U] [DecidableEq V]
  [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq B] [DecidableEq W]

/-- Conditioning a pair of independent inputs on a cancellative sum.
The second input is recovered from its sum label and the first input. -/
structure Slice (p : X → ℝ) (s : U → ℝ) (g : X × U → I)
    (a : I → ℝ) (r : I → X → ℝ) (d : I → X → U) : Prop where
  law : Law a
  rows : ∀ i, Law (r i)
  marginal : mixture a r = p
  second : push (fun z : I × X => d z.1 z.2) (joint a r) = s
  valid : ∀ i x, 0 < a i → 0 < r i x → g (x,d i x) = i
  entropy : H a + ∑ i, a i * H (r i) = H p + H s

theorem slice_exists (g : X × U → I) (hin : ∀ x, Function.Injective fun u => g (x,u))
    {p : X → ℝ} {s : U → ℝ} (hp : Law p) (hs : Law s) :
    ∃ (r : I → X → ℝ) (d : I → X → U),
      Slice p s g (push g (independent p s)) r d := by
  classical
  obtain ⟨u,_⟩ := hs.full
  let _ : Nonempty U := ⟨u⟩
  let d (i : I) (x : X) : U := Function.invFun (fun u => g (x,u)) i
  have inv (x : X) (u : U) : d (g (x,u)) x = u :=
    Function.leftInverse_invFun (hin x) u
  let l (z : X × U) := (g z,z.1)
  let t := independent p s
  let a := push g t
  have hc := independent_couples hp hs
  have h₀ := hc.law.pushforward l
  obtain ⟨r,hr,he⟩ := disintegrate h₀
  have h₁ : push Prod.fst (push l t) = a := push_comp Prod.fst l t
  rw [h₁] at he
  have inj : Function.Injective l := by
    rintro ⟨x,u₁⟩ ⟨y,u₂⟩ e
    have xy := congrArg Prod.snd e
    change x = y at xy
    subst y
    have eu : u₁ = u₂ := hin x (congrArg Prod.fst e)
    rw [eu]
  refine ⟨r,d,hc.law.pushforward g,hr,?_,?_,?_,?_⟩
  · change mixture a r = p
    rw [← push_joint_right,he,push_comp]
    exact hc.left
  · change push _ (joint a r) = _
    rw [he,push_comp]
    have h : (fun z : I × X => d z.1 z.2) ∘ l = Prod.snd := by
      funext z
      exact inv z.1 z.2
    rw [h]
    exact hc.right
  · intro i x hi hx
    have hh : 0 < joint a r (i,x) := mul_pos hi hx
    rw [he] at hh
    obtain ⟨⟨v,w⟩,_,hw⟩ := (push_pos_iff hc.law l (i,x)).mp hh
    change (g (v,w),v) = (i,x) at hw
    cases hw
    rw [inv]
  · change H a + ∑ i, a i * H (r i) = _
    rw [← H_joint a hr,he,H_push_inj l inj]
    exact H_independent p s hp hs

omit [DecidableEq I] [DecidableEq X] [Fintype U] in
private theorem fuse (w : I → ℝ) (r : I → X → ℝ) (s : J → Y → ℝ)
    (g : I → J) (h : X → Y) (k : J × Y → U)
    (hr : ∀ i, push h (r i) = s (g i)) :
    push (fun a : I × X => k (g a.1,h a.2)) (joint w r) =
      push k (joint (push g w) s) := by
  have e (i : I) : push (fun x => k (g i,h x)) (r i) =
      push (fun y => k (g i,y)) (s (g i)) := by
    rw [← hr i,push_comp]
    rfl
  rw [push_joint,push_joint]
  funext z
  simp only [mixture,e]
  exact (pushed_expectation g w (fun j => push (fun y => k (j,y)) (s j) z)).symm

private theorem expectation_coupled {p : X → ℝ} {q : Y → ℝ} {r : X × Y → ℝ}
    (hr : Coupling p q r) (s : X → ℝ) (t : Y → ℝ) :
    ∑ z, r z * (s z.1 + t z.2) = (∑ x, p x * s x) + ∑ y, q y * t y := by
  simp only [mul_add,sum_add_distrib]
  rw [← pushed_expectation Prod.fst r s, ← pushed_expectation Prod.snd r t,hr.left,hr.right]

/-- Lower bound for coupling entropy along an independent-product projection.
For additive tables the table jump is (x+y)+(u+v)=(x+u)+(y+v). -/
theorem sliced_bound (f : X × Y → A) (e : U × V → B) (m : I × J → W)
    {p : X → ℝ} {q : Y → ℝ} {s : U → ℝ} {t : V → ℝ}
    {g : X × U → I} {k : Y × V → J}
    (jump : ∀ x y u v x' y' u' v', f (x,y) = f (x',y') → e (u,v) = e (u',v') →
      m (g (x,u),k (y,v)) = m (g (x',u'),k (y',v')))
    {a : I → ℝ} {b : J → ℝ} {r : I → X → ℝ} {z : J → Y → ℝ}
    {d : I → X → U} {c : J → Y → V}
    (hr : Slice p s g a r d) (hz : Slice q t k b z c)
    {w : I × J → ℝ} (hw : Coupling a b w) :
    H (push m w) + (∑ y, w y * maxH f (r y.1) (z y.2)) ≤
      maxH f p q + maxH e s t := by
  choose R hR hE using fun j : I × J => maxH_exists f (hr.rows j.1) (hz.rows j.2)
  let P := joint w R
  have hP : Law P := hw.law.jointLaw (fun j => (hR j).law)
  let sec (x : (I × J) × X × Y) := (d x.1.1 x.2.1,c x.1.2 x.2.2)
  have first : Coupling p q (push Prod.snd P) := by
    have h₁ : mixture w (fun j => r j.1) = p := by
      rw [← hr.marginal, ← hw.left]
      exact funext fun x => (pushed_expectation Prod.fst w (fun i => r i x)).symm
    have h₂ : mixture w (fun j => z j.2) = q := by
      rw [← hz.marginal, ← hw.right]
      exact funext fun y => (pushed_expectation Prod.snd w (fun j => z j y)).symm
    unfold P
    rw [push_joint_right,← h₁,← h₂]
    exact mix_couples hw.law hR
  have second : Coupling s t (push sec P) := by
    refine ⟨hP.pushforward _,?_,?_⟩
    · rw [push_comp]
      have h := fuse w R r Prod.fst Prod.fst (fun a => d a.1 a.2) (fun j => (hR j).left)
      rw [hw.left,hr.second] at h
      exact h
    · rw [push_comp]
      have h := fuse w R z Prod.snd Prod.snd (fun a => c a.1 a.2) (fun j => (hR j).right)
      rw [hw.right,hz.second] at h
      exact h
  let full (x : (I × J) × X × Y) := (f x.2,e (sec x))
  have main : H (push full P) ≤ maxH f p q + maxH e s t := by
    refine (H_subadd (hP.pushforward full)).trans ?_
    have h₁ := first.le_maxH f
    have h₂ := second.le_maxH e
    rw [push_comp] at h₁ h₂
    rw [push_comp,push_comp]
    exact add_le_add h₁ h₂
  have hv (x : (I × J) × X × Y) (hx : 0 < P x) :
      g (x.2.1,(sec x).1) = x.1.1 ∧ k (x.2.2,(sec x).2) = x.1.2 := by
    change 0 < w x.1 * R x.1 x.2 at hx
    have hw' := pos_of_mul_pos_left hx ((hR x.1).law.1 x.2)
    have hR' := pos_of_mul_pos_right hx (hw.law.1 x.1)
    apply And.intro
    · apply hr.valid
      · rw [← hw.left]
        exact hw'.trans_le (le_push_self hw.law Prod.fst x.1)
      · rw [← (hR x.1).left]
        exact hR'.trans_le (le_push_self (hR x.1).law Prod.fst x.2)
    · apply hz.valid
      · rw [← hw.right]
        exact hw'.trans_le (le_push_self hw.law Prod.snd x.1)
      · rw [← (hR x.1).right]
        exact hR'.trans_le (le_push_self (hR x.1).law Prod.snd x.2)
  have hcoarse := joint_coarse hw.law (fun j => (hR j).law) m (fun _ => f)
  simp only [hE] at hcoarse
  refine hcoarse.trans ((H_coarsen hP full _ ?_).trans main)
  intro x y hx hy hxy
  obtain ⟨hx₁,hx₂⟩ := hv x hx
  obtain ⟨hy₁,hy₂⟩ := hv y hy
  obtain ⟨hf,he⟩ := Prod.mk.inj hxy
  have e₀ := jump x.2.1 x.2.2 (sec x).1 (sec x).2 y.2.1 y.2.2 (sec y).1 (sec y).2 hf he
  rw [hx₁,hx₂,hy₁,hy₂] at e₀
  exact Prod.ext e₀ hf

/-- One convolution step, retaining the exact coefficient θ from the
minimisation. The original table f is fixed, and e is the previous sum. -/
theorem growth_step {f : X × Y → A} {p : X → ℝ} {q : Y → ℝ} {θ : ℝ}
    (h : Minimizer f p q θ) {s : U → ℝ} {t : V → ℝ} (hs : Law s) (ht : Law t)
    (e : U × V → B) (g : X × U → I) (k : Y × V → J) (m : I × J → W)
    (hg : ∀ x, Function.Injective fun u => g (x,u))
    (hk : ∀ y, Function.Injective fun v => k (y,v))
    (jump : ∀ x y u v x' y' u' v', f (x,y) = f (x',y') → e (u,v) = e (u',v') →
      m (g (x,u),k (y,v)) = m (g (x',u'),k (y',v'))) :
    let a := push g (independent p s)
    let b := push k (independent q t)
    D m a b ≤ D e s t + θ * (H a + H b - H s - H t) := by
  intro a b
  obtain ⟨r,d,hr⟩ := slice_exists g hg h.left hs
  obtain ⟨z,c,hz⟩ := slice_exists k hk h.right ht
  change Slice p s g a r d at hr
  change Slice q t k b z c at hz
  obtain ⟨w,hw,he⟩ := maxH_exists m hr.law hz.law
  have hb := sliced_bound f e m jump hr hz hw
  rw [he] at hb
  have hlow (j : I × J) :
      w j * (maxH f p q - (1/2 + θ) * (H p + H q)) ≤
        w j * maxH f (r j.1) (z j.2) - (1/2 + θ) * (w j * (H (r j.1) + H (z j.2))) := by
    apply (mul_le_mul_of_nonneg_left
      (h.lower_maxH _ _ (hr.rows _) (hz.rows _)) (hw.law.1 j)).trans_eq
    ring
  have he' := sum_le_sum (s:=univ) (fun j _ => hlow j)
  rw [← sum_mul,hw.law.2,one_mul,sum_sub_distrib,← mul_sum,
    expectation_coupled hw (fun i => H (r i)) (fun j => H (z j))] at he'
  have h₁ : ∑ i, a i * H (r i) = H p + H s - H a := by linarith only [hr.entropy]
  have h₂ : ∑ j, b j * H (z j) = H q + H t - H b := by linarith only [hz.entropy]
  rw [h₁,h₂] at he'
  unfold D
  linarith only [he',hb]

end Sharp.FB

#print axioms Sharp.FB.sliced_bound
#print axioms Sharp.FB.growth_step

