module
public import Dense50.Minimax
import all Dense50.Trial
/-! Conditional deficiency is convex in the law. For a fixed label,
revealing both input projections can therefore be used as an upper
estimate for the residual deficiency after revealing their sum. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family

def residual (T : Flat G) (p : Point G) := h T (p.fibers T)

lemma cond_mix {P : LawFam G} {p : Point G} (a : Mean P p) (T : Flat G) :
    (p.proj T).ent + P.avg Point.ent ≤ p.ent + P.avg (fun u => (u.proj T).ent) := by
  classical
  let A := joint P.p (fun i => (P.val i).p)
  let B := push Prod.swap A
  have hA : Law A := P.law.jointLaw (fun i => (P.val i).law)
  have hB : Law B := hA.pushforward _
  have e : push Prod.fst B = p.p := by
    rw [show B = push Prod.swap A from rfl,push_comp]
    change push Prod.snd A = _
    rw [show A = joint P.p (fun i => (P.val i).p) from rfl,push_joint_right]
    exact funext a
  obtain ⟨r,hr,hj⟩ := disintegrate hB
  have u := joint_coarse (hB.pushforward Prod.fst) hr T.mkQ (fun _ => id)
  simp only [push_id',id_eq,hj] at u
  have k := H_joint (push Prod.fst B) hr
  rw [hj] at k
  rw [e] at u k
  have d : H B = H A := H_push_inj _ (Equiv.prodComm P.I G).injective _
  have y : H A = H P.p + P.avg Point.ent := H_joint P.p (fun i => (P.val i).law)
  have r' : H (push (fun a : G × P.I => (T.mkQ a.1,a.2)) B) =
      H P.p + P.avg (fun u => (u.proj T).ent) := by
    unfold B A
    rw [push_comp]
    refine Eq.trans ?_ (trial_chain P.p (fun i => (P.val i).law) T.mkQ)
    apply H_same hA
    rintro ⟨i,x⟩ ⟨j,b⟩ _ _
    simp [and_comm]
  rw [r'] at u
  change (p.proj T).ent + (∑ i, p.p i * H (r i)) ≤ _ at u
  change _ ≤ H p.p + _
  linarith only [u,k,d,y]

lemma residual_expr (T : Flat G) (p : Point G) :
    residual T p = cap T - (p.ent - (p.proj T).ent) := by
  rw [residual,h_as_avg,Point.ent_fibers]

lemma residual_convex {P : LawFam G} {p : Point G} (a : Mean P p) (T : Flat G) :
    residual T p ≤ P.avg (residual T) := by
  have e : residual T = fun p => cap T - (p.ent - (p.proj T).ent) :=
    funext (residual_expr T)
  rw [e]
  simp only [avg_sub,avg_const]
  linarith only [cond_mix a T]

lemma residual_nonneg (T : Flat G) (p : Point G) : 0 ≤ residual T p :=
  h_nonneg (Point.fibers_within _ _)

lemma residual_fits {T : Flat G} {p : Point G} (hp : p.within T) :
    residual T p = loss T p := by
  have a := profile_top (pure_fit hp)
  rw [profile,avg_pure,show tax T T = 0 from sub_self _] at a
  rw [residual_expr,loss]
  linarith only [a]

omit [DecidableEq G] in
lemma residual_cut (T : Flat G) (P : LawFam G) :
    h T (cut P T) = P.avg (residual T) := by
  rw [h,cut,avg_bind]
  rfl

lemma residual_shift (T : Flat G) (x p : Point G) :
    residual T (x+p) ≤ (p.fibers T).avg (fun y => residual T (x+y)) := by
  have b : Mean (Family.pure x) x := fun _ => avg_pure _ _
  have e : Mean (p.fibers T) p := by
    intro y
    simpa only [cut,avg_bind,avg_pure] using mean_cut p T y
  have g := residual_convex (mean_sum b e) T
  simpa only [add_eq_plus,addLaw,avg_bind,avg_map,avg_pure] using g

#print axioms residual_shift
end Dense50
