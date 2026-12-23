module
public import Dense50.Residual
public import Mathlib.Data.Finset.Dedup
/-! Evaluate one of each labelled family in any order. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family

variable {I : Type} {P : I → LawFam G}

def listAverage (P : I → LawFam G) (f : Point G → ℝ) (x : Point G) : List I → ℝ
  | [] => f x
  | i::is => (P i).avg (fun p => listAverage P f (x+p) is)

lemma list_symm (P : I → LawFam G) (f : Point G → ℝ) (x : Point G)
    {l r : List I} (e : l.Perm r) : listAverage P f x l = listAverage P f x r := by
  induction e generalizing x with
  | nil => rfl
  | cons a _ h =>
    rw [listAverage,listAverage]
    exact Family.avg_congr _ fun _ _ => h _
  | swap a b t =>
    simp only [listAverage]
    rw [exchange (P b) (P a) (fun y z => listAverage P f (x+y+z) t)]
    exact Family.avg_congr _ fun i _ => Family.avg_congr _ fun j _ =>
      congrArg (fun z => listAverage P f z t) (add_right_comm _ _ _)
  | trans _ _ h k => exact (h x).trans (k x)

def eachOnce (P : I → LawFam G) (f : Point G → ℝ) (x : Point G) (S : Finset I) :=
  listAverage P f x S.toList

omit [Module (ZMod 2) G] in
lemma once_empty (f : Point G → ℝ) (x : Point G) :
    eachOnce P f x ∅ = f x := by simp [eachOnce,listAverage]

variable [DecidableEq I]
lemma once_cons (P : I → LawFam G) (f : Point G → ℝ) (x : Point G)
    {S : Finset I} {i : I} (hi : i ∈ S) :
    eachOnce P f x S = (P i).avg (fun y => eachOnce P f (x+y) (S.erase i)) := by
  have h : S.toList.Perm (i::(S.erase i).toList) := by
    apply List.perm_ext_iff_of_nodup S.nodup_toList
       (List.nodup_cons.mpr ⟨by simp,Finset.nodup_toList _⟩) |>.mpr
    intro a
    simp only [mem_toList,List.mem_cons,mem_erase]
    by_cases d : a=i
    · subst a; simp [hi]
    · simp [*]
  exact list_symm P f x h

omit [DecidableEq I] in
lemma once_convex (P : I → LawFam G) (T : Flat G) (S : Finset I) (x p : Point G) :
    eachOnce P (residual T) (x+p) S ≤
    (p.fibers T).avg (fun y => eachOnce P (residual T) (x+y) S) := by
  unfold eachOnce
  generalize S.toList = l
  induction l generalizing x with
  | nil => exact residual_shift T x p
  | cons i l ih =>
    simp only [listAverage]
    rw [exchange (p.fibers T) (P i) (fun z y => listAverage P (residual T) (x+z+y) l)]
    apply Family.avg_le
    intro j _
    have a := ih (x+(P i).val j)
    simpa only [add_right_comm x ((P i).val j)] using a

lemma once_pure (p : I → Point G) {S : Finset I} (a : ∀ i ∈ S, P i = Family.pure (p i))
    (f : Point G → ℝ) (x : Point G) :
    eachOnce P f x S = f (x+∑ i ∈ S, p i) := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp [once_empty]
  | @insert i S hi ih =>
    rw [once_cons _ _ _ (mem_insert_self i S),a _ (mem_insert_self i S),avg_pure,
      erase_insert hi,sum_insert hi,←add_assoc]
    exact ih (fun j hj => a j (mem_insert_of_mem hj)) _

variable [Fintype I]

def combine (P : I → LawFam G) {p : I → ℝ} (hp : Law p) : LawFam G :=
  let A : Family I := ⟨I,p,hp,id⟩
  A.bind P

omit [AddCommGroup G] [DecidableEq G] [Module (ZMod 2) G] [DecidableEq I] in
lemma combine_avg (P : I → LawFam G) {p : I → ℝ} (hp : Law p) (f : Point G → ℝ) :
    (combine P hp).avg f = ∑ i, p i * (P i).avg f := by
  rw [combine,avg_bind]
  rfl

#print axioms once_convex
end Dense50
