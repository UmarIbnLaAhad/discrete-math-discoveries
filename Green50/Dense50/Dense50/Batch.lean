module
public import Dense50.Condition
/-! Repeated observations and their mean deficiencies. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family

lemma ent_meet (S : Flat G) (P Q : LawFam G) :
    h S (meet P Q) = h S P + h S Q - h S (addLaw P Q) := by
  have step (p q : Point G) : (p.sides q).avg (loss S) =
      loss S p + loss S q - loss S (p.plus q) := by
    unfold loss
    rw [avg_sub,avg_const,Point.entropy_sides]
    ring
  simp only [h,meet,addLaw,avg_bind,avg_map,step,avg_sub,avg_add,avg_const]

/-- Posterior of a representative of a batch of m samples, retaining
their differences. The default at m=0 is not used. -/
def batch (P : LawFam G) : ℕ → LawFam G
  | 0 => P
  | 1 => P
  | (m+1)+1 => meet (batch P (m+1)) P

lemma batch_add (P : LawFam G) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (f : Point G → ℝ) :
    (batch P (a+b)).avg f = (meet (batch P a) (batch P b)).avg f := by
  induction b, hb using Nat.le_induction generalizing f with
  | base =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    rfl
  | succ b hb ih =>
    have step : batch P (b+1) = meet (batch P b) P := by
      cases b with
      | zero => omega
      | succ b => rfl
    have step' : batch P (a+(b+1)) = meet (batch P (a+b)) P := by
      rw [← Nat.add_assoc]
      exact (by generalize e : a+b = c; cases c with
                | zero => omega
                | succ c => rfl)
    rw [step',step,← meet_assoc]
    simpa only [meet, avg_bind] using ih (fun p => P.avg fun q => (p.sides q).avg f)

lemma batch_cut (P : LawFam G) (T : Flat G) (n : ℕ) (f : Point G → ℝ) :
    (batch (cut P T) n).avg f = (cut (batch P n) T).avg f := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    match n with
    | 0 | 1 => rfl
    | n+2 =>
      rw [batch,batch,← cut_meet]
      have e := ih (n+1) (by omega) (fun p => (cut P T).avg fun q => (p.sides q).avg f)
      simpa only [meet,avg_bind] using e

lemma batch_fits {P : LawFam G} {S : Flat G} (hp : Fits P S) (n : ℕ) :
    Fits (batch P n) S := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => exact hp
    | n+2 =>
      rw [batch]
      exact fits_meet (ih _ (by omega))

def obs (S : Flat G) (P : LawFam G) (n : ℕ) := (n:ℝ)*h S P - h S (batch P n)

lemma obs_one (S : Flat G) (P : LawFam G) :
    obs S P 1 = 0 := by simp [obs,batch]

lemma obs_add (S : Flat G) (P : LawFam G) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    obs S P (a+b) = obs S P a + obs S P b + h S (addLaw (batch P a) (batch P b)) := by
  have hs : h S (batch P (a+b)) = h S (meet (batch P a) (batch P b)) :=
    batch_add P ha hb _
  simp only [obs,hs,ent_meet,Nat.cast_add]
  ring

lemma obs_two (S : Flat G) (P : LawFam G) :
    obs S P 2 = h S (addLaw P P) := by
  simpa [obs_one,batch] using obs_add S P (a:=1) (b:=1) (by decide) (by decide)
