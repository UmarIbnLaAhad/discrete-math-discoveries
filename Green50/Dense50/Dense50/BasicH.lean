module
public import Dense50.ProfileBase
/-! Simple estimates used in both posterior arguments. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]


open Family

variable {S T : Flat G} {P Q : LawFam G}

omit [DecidableEq G] in
lemma cost_nonneg (k : T ≤ S) : 0 ≤ tax S T := by
  have c : Fintype.card T ≤ Fintype.card S :=
    Fintype.card_le_of_injective (fun x => ⟨x.1,k x.2⟩) (by
      intro a b e
      exact Subtype.ext (congrArg (fun z : S => z.val) e))
  exact sub_nonneg.mpr (log_le_log (by positivity) (Nat.cast_le.mpr c))

omit [DecidableEq G] in
lemma pure_fit {p : Point G} (u : p.within S) : Fits (Family.pure p) S :=
  fun _ _ => u

lemma h_sum_left (S : Flat G) (P Q : LawFam G) : h S (addLaw P Q) ≤ h S P := by
  simp only [h,addLaw,avg_bind,avg_map]
  refine P.avg_le (fun i hi => ?_)
  calc
    _ ≤ Q.avg (fun _ => loss S (P.val i)) := Q.avg_le fun j _ =>
      sub_le_sub_left (Point.ent_plus _ _) _
    _ = _ := avg_const _ _

omit [DecidableEq G] in
lemma prof_le (S T : Flat G) (P : LawFam G) : profile S P T ≤ h S P := by
  classical
  have k : P.avg Point.ent ≤ P.avg (fun p => (p.proj T).ent + cap T) :=
    P.avg_le fun i _ => MartonBridge.entropy_le_quotient_add_card (P.val i).law T
  rw [avg_add,avg_const] at k
  rw [h,profile,tax]
  unfold loss
  rw [avg_sub,avg_const]
  linarith only [k]

omit [DecidableEq G] in
lemma Spread.weaken {x y : ℝ} (hp : Spread S P x) (a : x≤y) : Spread S P y :=
  fun T ht => (hp T ht).trans (mul_le_mul_of_nonneg_right a (cost_nonneg ht))
omit [DecidableEq G] in
lemma tax_add (S U T : Flat G) : tax S T = tax S U + tax U T := by
  unfold tax
  ring
