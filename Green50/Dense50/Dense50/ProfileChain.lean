module
public import Dense50.ProfileBase
/-! Conditional entropy identities for a single projection. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]
variable {p q : Point G} {P Q : LawFam G} {S T U : Flat G}


namespace Point
variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq G] [Fintype X] in
private lemma joint_classes (p : Point G) (U : Flat G) (g : G → X) :
    joint (p.proj U).p (fun c => push g (p.atClass U c).p) =
      push (fun x => (U.mkQ x,g x)) p.p := by
  funext z
  obtain ⟨c,y⟩ := z
  simp only [joint,push,mul_sum,mul_ite,mul_zero,class_weight,Prod.mk.injEq,
    Submodule.mkQ_apply]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : (Submodule.Quotient.mk x : G ⧸ U) = c <;>
    by_cases b : g x = y <;> simp [a,b]

omit [DecidableEq G] in
lemma fibre_ent (p : Point G) (U : Flat G) (g : G → X)
    (pass : ∀ x y, g x = g y → U.mkQ x = U.mkQ y) :
    (p.proj U).ent + (p.fibers U).avg (fun x => (x.image g).ent) =
      (p.image g).ent := by
  have a := H_joint (p.proj U).p (fun c => (p.atClass U c).law.pushforward g)
  rw [joint_classes] at a
  apply a.symm.trans
  exact H_same p.law _ _ (fun x y _ _ => by
    rw [Prod.mk.injEq]
    exact ⟨And.right,fun e => ⟨pass x y e,e⟩⟩)

lemma ent_fibers (p : Point G) (T : Flat G) :
    (p.fibers T).avg ent = p.ent - (p.proj T).ent := by
  have e : ∀ x : Point G, (x.image id).ent = x.ent := by
    intro x
    simp only [ent,image,push_id']
  have a := p.fibre_ent T id (fun x y k => congrArg T.mkQ k)
  simp only [e] at a
  linarith only [a]

omit [DecidableEq G] in
lemma proj_fibers (p : Point G) (htu : T ≤ U) :
    (p.fibers U).avg (fun x => (x.proj T).ent) =
      (p.proj T).ent - (p.proj U).ent := by
  have a := p.fibre_ent U T.mkQ (fun x y k =>
    (Submodule.Quotient.eq U).mpr (htu ((Submodule.Quotient.eq T).mp k)))
  change (p.proj U).ent + (p.fibers U).avg (fun x => (x.proj T).ent) =
    (p.proj T).ent at a
  linarith only [a]
end Point

omit [DecidableEq G] in
lemma h_as_avg (S : Flat G) (P : LawFam G) :
    h S P = cap S - P.avg Point.ent := by
  change P.avg (fun p => cap S - p.ent) = _
  rw [Family.avg_sub,Family.avg_const]

theorem h_cut (P : LawFam G) (S T : Flat G) :
    h T (cut P T) = h S P - profile S P T := by
  simp only [h_as_avg,cut,profile,tax,Family.avg_bind,Family.avg_sub,
    Point.ent_fibers]
  ring

omit [DecidableEq G] in
theorem profile_cut (P : LawFam G) (S : Flat G) (htu : T ≤ U) :
    profile U (cut P U) T = profile S P T - profile S P U := by
  simp only [cut,profile,tax,Family.avg_bind,Point.proj_fibers _ htu,Family.avg_sub]
  ring

omit [DecidableEq G] in
lemma profile_mono (P : LawFam G) (S : Flat G) (htu : T ≤ U) :
    profile S P U ≤ profile S P T := by
  have a := profile_nonneg (fits_cut P U) htu
  rw [profile_cut P S htu] at a
  exact sub_nonneg.mp a
