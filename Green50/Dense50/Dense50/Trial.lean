module
public import FBInfoChain
public import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic.Linarith

/-! Two independent conditional trials in the entropy curvature argument. -/
set_option autoImplicit false
@[expose] public noncomputable section

open Sharp.FB Finset
namespace Dense50

private theorem trial_chain {I X Z : Type} [Fintype I] [Fintype X] [Fintype Z]
    [DecidableEq I] [DecidableEq Z] (w : I → ℝ) {r : I → X → ℝ}
    (hr : ∀ i, Law (r i)) (f : X → Z) :
    H (push (fun a : I × X => (a.1,f a.2)) (joint w r)) =
      H w + ∑ i, w i * H (push f (r i)) := by
  have hp : push (fun a : I × X => (a.1,f a.2)) (joint w r) =
      joint w (fun i => push f (r i)) := by
    funext a
    rcases a with ⟨i,z⟩
    simp only [push,joint,Fintype.sum_prod_type_right, Prod.mk.injEq, ite_and,
      Fintype.sum_ite_eq',mul_sum,mul_ite,mul_zero]
  rw [hp]
  exact H_joint w (fun i => (hr i).pushforward f)

private theorem trial_submod {G : Type} [Fintype G] [DecidableEq G] {p : G × G × G → ℝ}
    (hp : Law p) :
    H (push Prod.fst p) + H p ≤
      H (push (fun a => (a.1,a.2.1)) p) + H (push (fun a => (a.1,a.2.2)) p) := by
  obtain ⟨r,hr,he⟩ := disintegrate hp
  have hb := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (H_subadd (hr i)) ((hp.pushforward Prod.fst).1 i))
  simp only [mul_add, sum_add_distrib] at hb
  have ha := H_joint (push Prod.fst p) hr
  have hu := trial_chain (push Prod.fst p) hr Prod.fst
  have hv := trial_chain (push Prod.fst p) hr Prod.snd
  rw [he] at ha hu hv
  rw [ha,hu,hv]
  linarith only [hb]

private theorem trial_bound {X G : Type} [Fintype X] [Fintype G]
    [DecidableEq G] [AddCommGroup G] {p : X → ℝ} (hp : Law p)
    (a b : X → G) :
    H (push (fun x => (a x+b x,a x)) p) ≤ H (push a p)+H (push b p) := by
  let q := push (fun x => (a x,b x)) p
  have h := H_subadd (hp.pushforward (fun x => (a x,b x)))
  rw [push_comp,push_comp] at h
  have hi : Function.Injective (fun u : G × G => (u.1+u.2,u.1)) := by
    rintro ⟨x,y⟩ ⟨u,v⟩ hs
    simp only [Prod.mk.injEq] at hs
    obtain ⟨hs,rfl⟩ := hs
    rw [add_left_cancel hs]
  have e := H_push_inj _ hi q
  unfold q at e
  rw [push_comp] at e
  exact e.le.trans h

private theorem trial_lower {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (w : G → ℝ) (Y : G → G → ℝ) (hw : Law w) (hY : ∀ t, Law (Y t)) :
    (∑ t, w t * H (push (fun z : G × G => z.1 + z.2) (independent (Y t) (Y t)))) ≤
    H (push (fun z : G × G × G => z.2.1+z.2.2+z.1)
      (joint w (fun t => independent (Y t) (Y t)))) := by
  rw [push_joint]
  have h := H_mixture hw (fun t =>
    (independent_couples (hY t) (hY t)).law.pushforward
      (fun z : G × G => z.1+z.2+t))
  refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) h
  have hi : Function.Injective (fun x : G => x+t) := fun _ _ e => add_right_cancel e
  have e := H_push_inj _ hi
    (push (fun z : G × G => z.1+z.2) (independent (Y t) (Y t)))
  rw [push_comp] at e
  exact congrArg (fun u => w t * u) e.symm

/-- Draw t with law w and two independent copies of U given t, with
law Y t. Put V = U+t. The entropy of the conditional sum of the
copies, plus twice H(t,U), is at most H(t) + 2H(U) + 2H(V). -/
theorem trial {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]
    (w : G → ℝ) (Y : G → G → ℝ) (hw : Law w) (hY : ∀ t, Law (Y t)) :
    (∑ t, w t * H (push (fun z : G × G => z.1 + z.2) (independent (Y t) (Y t)))) +
      2 * (H w + ∑ t, w t * H (Y t)) ≤
    H w + 2 * H (mixture w Y) + 2 * H (mixture w (fun t => push (fun x => x+t) (Y t))) := by
  let r t := independent (Y t) (Y t)
  let p := joint w r
  let U₁ (z : G × G × G) := z.2.1
  let U₂ (z : G × G × G) := z.2.2
  let V₁ (z : G × G × G) := z.2.1+z.1
  let V₂ (z : G × G × G) := z.2.2+z.1
  let D (z : G × G × G) := z.2.1+z.2.2+z.1
  have hr (t) : Law (r t) := (independent_couples (hY t) (hY t)).law
  have hp : Law p := hw.jointLaw hr
  have er (t) : H (r t) = H (Y t) + H (Y t) :=
    H_independent _ _ (hY t) (hY t)
  have ep : H p = H w + (∑ t, w t * H (Y t)) + (∑ t, w t * H (Y t)) := by
    unfold p
    rw [H_joint w hr]
    simp only [er,mul_add,sum_add_distrib,add_assoc]
  have left (t) : push Prod.fst (r t) = Y t :=
    (independent_couples (hY t) (hY t)).left
  have right (t) : push Prod.snd (r t) = Y t :=
    (independent_couples (hY t) (hY t)).right
  have h₁ : push U₁ p = mixture w Y := by
    unfold p U₁
    rw [push_joint]
    change mixture w (fun t => push Prod.fst (r t)) = _
    simp only [left]
  have h₂ : push U₂ p = mixture w Y := by
    unfold p U₂
    rw [push_joint]
    change mixture w (fun t => push Prod.snd (r t)) = _
    simp only [right]
  have k₁ : push V₁ p = mixture w (fun t => push (fun x => x+t) (Y t)) := by
    unfold V₁ p
    rw [push_joint]
    change mixture w (fun t => push ((fun x => x+t) ∘ Prod.fst) (r t)) = _
    simp only [← push_comp,left]
  have k₂ : push V₂ p = mixture w (fun t => push (fun x => x+t) (Y t)) := by
    unfold V₂ p
    rw [push_joint]
    change mixture w (fun t => push ((fun x => x+t) ∘ Prod.snd) (r t)) = _
    simp only [← push_comp,right]
  have de : D = fun z => U₁ z + V₂ z := by
    funext z
    simp only [D,U₁,V₂,add_assoc]
  have df : D = fun z => V₁ z + U₂ z := by
    funext z
    simp only [D,V₁,U₂,add_right_comm]
  let repr (z : G × G × G) := (D z,U₁ z,V₁ z)
  have inj : Function.Injective repr := by
    rintro ⟨t,a,b⟩ ⟨s,c,d⟩ h
    simp only [repr,D,U₁,V₁,Prod.mk.injEq] at h
    obtain ⟨e,rfl,f⟩ := h
    obtain rfl := add_left_cancel f
    rw [add_left_cancel (add_right_cancel e)]
  have hs := trial_submod (hp.pushforward repr)
  rw [push_comp,H_push_inj _ inj,push_comp,push_comp] at hs
  change H (push D p) + H p ≤ H (push (fun z => (D z, U₁ z)) p) +
    H (push (fun z => (D z, V₁ z)) p) at hs
  have a := trial_bound hp U₁ V₂
  have b := trial_bound hp V₁ U₂
  rw [h₁,k₂,show (fun z => (U₁ z + V₂ z, U₁ z)) = fun z => (D z,U₁ z) by rw [de]] at a
  rw [k₁,h₂,show (fun z => (V₁ z + U₂ z, V₁ z)) = fun z => (D z,V₁ z) by rw [df]] at b
  have l : (∑ t, w t * H (push (fun z : G × G => z.1 + z.2) (independent (Y t) (Y t)))) ≤
    H (push D p) := trial_lower w Y hw hY
  linarith only [a,b,hs,ep,l]

#print axioms trial
end Dense50

