module
public import Dense50.ProfileBase
/-! Compare a projected sum with the sum conditioned on both component labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]
variable {p q : Point G} {P Q : LawFam G} {S T U : Flat G}


namespace Point
lemma proj_plus (p q : Point G) (U : Flat G) :
    (p.plus q).proj U = (p.proj U).plus (q.proj U) := by
  apply Point.ext
  intro x
  change push U.mkQ (push (fun z : G × G => z.1+z.2) (independent p.p q.p)) x =
    push (fun z : (G ⧸ U) × (G ⧸ U) => z.1+z.2)
      (independent (push U.mkQ p.p) (push U.mkQ q.p)) x
  rw [independent_push_left, independent_push_right, push_comp,push_comp,push_comp]
  simp only [Function.comp_def,map_add]

lemma proj_plus_ge (p q : Point G) (T : Flat G) :
    (p.proj T).ent ≤ ((p.plus q).proj T).ent := by
  rw [proj_plus]
  exact ent_plus _ _

private lemma pair_classes (p q : Point G) (U : Flat G) :
    joint ((p.proj U).pair (q.proj U)).p
      (fun c : (G ⧸ U) × (G ⧸ U) => ((p.atClass U c.1).pair (q.atClass U c.2)).p) =
    push (fun z : G × G => ((U.mkQ z.1,U.mkQ z.2),z)) (p.pair q).p := by
  funext z
  obtain ⟨⟨c,d⟩,x,y⟩ := z
  rw [push,sum_eq_single (x,y)]
  · change (p.proj U).p c * (q.proj U).p d *
        ((p.atClass U c).p x * (q.atClass U d).p y) = _
    rw [mul_mul_mul_comm, class_weight, class_weight]
    by_cases a : (Submodule.Quotient.mk x : G ⧸ U) = c <;>
      by_cases b : (Submodule.Quotient.mk y : G ⧸ U) = d <;>
        simp [a,b,Submodule.mkQ_apply,pair,independent]
  · intro a _ e
    exact ite_eq_right (fun h => e (congrArg Prod.snd h))
  · simp

variable {X : Type} [Fintype X] [DecidableEq X]

lemma cond_sum (p q : Point G) (U : Flat G) (g : G → X)
    (hg : ∀ x y, g x = g y → U.mkQ x = U.mkQ y) :
    ((p.plus q).proj U).ent +
      (p.fibers U).avg (fun a => (q.fibers U).avg fun b => ((a.plus b).image g).ent) ≤
      ((p.plus q).image g).ent := by
  let lab := (p.proj U).pair (q.proj U)
  let mix := fun c : (G ⧸ U) × (G ⧸ U) =>
    (p.atClass U c.1).pair (q.atClass U c.2)
  have a := joint_coarse lab.law (fun c => (mix c).law)
    (fun c => c.1+c.2) (fun _ z => g (z.1+z.2))
  have e : H (push (fun z : (G ⧸ U) × (G ⧸ U) => z.1+z.2) lab.p) =
      ((p.plus q).proj U).ent := by rw [proj_plus]; rfl
  rw [e, Fintype.sum_prod_type] at a
  unfold lab mix at a
  rw [pair_classes,push_comp] at a
  have l : (p.fibers U).avg (fun a => (q.fibers U).avg fun b => ((a.plus b).image g).ent) =
      ∑ i, ∑ j, ((p.proj U).pair (q.proj U)).p (i,j) *
        H (push (fun z : G × G => g (z.1+z.2)) (((p.atClass U i).pair (q.atClass U j)).p)) := by
    simp only [fibers,avg_label,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← mul_assoc]
    congr 1
    change H (push g (push (fun z : G × G => z.1+z.2) _)) = _
    rw [push_comp]
    rfl
  rw [l]
  refine a.trans ?_
  change _ ≤ H (push g (push (fun z : G × G => z.1+z.2) (p.pair q).p))
  rw [push_comp]
  apply H_coarsen (p.pair q).law
  intro v w _ _ k
  simp only [Function.comp_def,Prod.mk.injEq]
  exact ⟨by rw [← map_add,← map_add]; exact hg _ _ k,k⟩
end Point

theorem profile_sum_le (S T : Flat G) (P Q : LawFam G) :
    profile S (addLaw P Q) T ≤ profile S P T := by
  unfold profile addLaw
  rw [Family.avg_bind]
  apply sub_le_sub_left
  apply P.avg_le
  intro i _
  rw [Family.avg_map]
  exact (Family.avg_const Q _).symm.le.trans
    (Q.avg_le (fun j _ => (P.val i).proj_plus_ge (Q.val j) T))
