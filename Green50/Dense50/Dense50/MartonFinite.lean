module

public import FBInfoSums
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

/-! Restriction of an entropy-small quotient to a given support coset. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section
open scoped Classical
open Sharp.FB Finset Real

namespace Dense50.MartonBridge

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]
  {p : G → ℝ}

/-- A law supported in a single S-coset has its self-sum supported in S. -/
lemma sum_entropy_le (hp : Law p) (S : Submodule (ZMod 2) G)
    (hS : ∀ x y, 0 < p x → 0 < p y → x-y ∈ S) :
    H (push (fun z : G × G => z.1 + z.2) (independent p p)) ≤ Real.log (Fintype.card S) := by
  let f : G × G → S := fun z => if h : z.1+z.2 ∈ S then ⟨z.1+z.2,h⟩ else 0
  have b := (independent_couples hp hp).law
  have e (z : G × G) (h : 0 < independent p p z) : (f z).val = z.1+z.2 := by
    have hx : 0 < p z.1 := by
      by_contra! k
      exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg k (hp.1 _))
    have hy : 0 < p z.2 := by
      by_contra! k
      exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (hp.1 _) k)
    have a := hS _ _ hx hy
    rw [ZModModule.sub_eq_add] at a
    simp [f,a]
  refine le_trans (H_coarsen b f _ ?_) (H_le_card (b.pushforward f))
  intro x y hx hy eq
  exact (e x hx).symm.trans ((congrArg Subtype.val eq).trans (e y hy))

omit [DecidableEq G] in
lemma quotient_meet_le (hp : Law p) (S U : Submodule (ZMod 2) G)
    (hS : ∀ x y, 0 < p x → 0 < p y → x-y ∈ S) :
    H (push (fun x => (Submodule.Quotient.mk x : G ⧸ (U ⊓ S))) p) ≤
      H (push (fun x => (Submodule.Quotient.mk x : G ⧸ U)) p) := by
  apply H_coarsen hp
  intro x y hx hy e
  exact (Submodule.Quotient.eq _).mpr ⟨(Submodule.Quotient.eq U).mp e,hS x y hx hy⟩

lemma entropy_le_quotient_add_card (hp : Law p) (T : Submodule (ZMod 2) G) :
    H p ≤ H (push (fun x => (Submodule.Quotient.mk x : G ⧸ T)) p) + Real.log (Fintype.card T) := by
  let q : G → G ⧸ T := Submodule.Quotient.mk
  choose s hs using Submodule.Quotient.mk_surjective T
  let f : G → T := fun x => ⟨x-s (q x),(Submodule.Quotient.eq T).mp (hs (q x)).symm⟩
  let l : G → (G ⧸ T) × T := fun x => (q x, f x)
  have inj : Function.Injective l := by
    intro x y e
    have a : q x=q y := congrArg Prod.fst e
    have b : x-s (q x)=y-s (q y) := congrArg (fun z => (Prod.snd z).val) e
    rw [a] at b
    exact sub_left_inj.mp b
  have k := H_subadd (hp.pushforward l)
  rw [H_push_inj l inj p,push_comp,push_comp] at k
  exact k.trans (add_le_add le_rfl (H_le_card (hp.pushforward f)))

theorem in_subspace (hp : Law p) (S U : Submodule (ZMod 2) G)
    (hS : ∀ x y, 0 < p x → 0 < p y → x-y ∈ S)
    (hU : H (push (fun x => (Submodule.Quotient.mk x : G ⧸ U)) p) ≤
      12 * (H (push (fun z : G × G => z.1+z.2) (independent p p)) - H p)) :
    ∃ T : Submodule (ZMod 2) G, T ≤ S ∧
      H (push (fun x => (Submodule.Quotient.mk x : G ⧸ T)) p) ≤
      12 * (H (push (fun z : G × G => z.1+z.2) (independent p p)) - H p) ∧
      Real.log (Fintype.card S) - Real.log (Fintype.card T) ≤
      13 * (Real.log (Fintype.card S) - H p) := by
  have a := (quotient_meet_le hp S U hS).trans hU
  exact ⟨U ⊓ S, inf_le_right, a, by
    linarith only [sum_entropy_le hp S hS,a,entropy_le_quotient_add_card hp (U ⊓ S)]⟩
