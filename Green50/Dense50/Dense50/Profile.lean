module
public import Dense50.ProfileChain
public import Dense50.ProfileSum

/-! A comparison for a fresh second label, and entropy after
separate projection of independent summands. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]
variable {p q : Point G} {P Q : LawFam G} {S U T : Flat G}


private theorem point_increment (p q : Point G) (htu : T ≤ U) :
    (q.proj U).ent + ((p.proj T).ent - (p.proj U).ent) ≤
      ((p.plus q).proj T).ent := by
  have a := p.cond_sum q U T.mkQ (fun x y k =>
    (Submodule.Quotient.eq U).mpr (htu ((Submodule.Quotient.eq T).mp k)))
  refine le_trans (add_le_add ?_ ?_) a
  · rw [Point.plus_comm]
    exact q.proj_plus_ge p U
  · rw [← p.proj_fibers htu]
    apply Family.avg_le
    intro i _
    exact (Family.avg_const (q.fibers U) _).symm.le.trans
      ((q.fibers U).avg_le (fun j _ =>
        ((p.fibers U).val i).proj_plus_ge ((q.fibers U).val j) T))

-- Retain the fitted-support arguments of the comparison API, even though
-- the difference of profiles is independent of the ambient reference.
set_option linter.unusedVariables false in
/-- Only the second sample needs its profile at U. The estimate actually
works for any reference space S, including the fitted one used here. -/
theorem point_fresh (hp : p.within S) (hq : q.within S) (hu : U ≤ S) (ht : T ≤ S) :
    profile S (Family.pure (p.plus q)) T ≤
      profile S (Family.pure q) U + profile S (Family.pure p) (U⊓T) -
      profile S (Family.pure p) U := by
  apply (profile_mono _ S (inf_le_right : U⊓T ≤ T)).trans
  simp only [profile,Family.avg_pure]
  linarith only [point_increment p q (inf_le_left : U⊓T ≤ U)]

private theorem point_cut_sum (p q : Point G) (T : Flat G) :
    ((p.plus q).proj T).ent +
      (p.fibers T).avg (fun a => (q.fibers T).avg fun b => (a.plus b).ent) ≤
    (p.plus q).ent := by
  have e : ∀ x : Point G, (x.image id).ent = x.ent := by
    intro x
    simp only [Point.ent,Point.image,push_id']
  have k := p.cond_sum q T id (fun x y h => congrArg T.mkQ h)
  simpa only [e] using k

theorem h_cut_sum (S T : Flat G) (P Q : LawFam G) :
    h S (addLaw P Q) ≤ profile S (addLaw P Q) T + h T (addLaw (cut P T) (cut Q T)) := by
  have a : (P.avg (fun p => Q.avg fun q => ((p.plus q).proj T).ent +
            (p.fibers T).avg (fun x => (q.fibers T).avg fun y => (x.plus y).ent))) ≤
        P.avg (fun p => Q.avg fun q => (p.plus q).ent) :=
    P.avg_le (fun i _ => Q.avg_le (fun j _ => point_cut_sum (P.val i) (Q.val j) T))
  have swap (p : Point G) :
      ((p.fibers T).avg fun x => Q.avg fun q => (q.fibers T).avg fun y => (x.plus y).ent) =
      (Q.avg fun q => (p.fibers T).avg fun x => (q.fibers T).avg fun y => (x.plus y).ent) :=
    Family.exchange (p.fibers T) Q (fun x q => (q.fibers T).avg fun y => (x.plus y).ent)
  simp only [Family.avg_add] at a
  simp only [h_as_avg,profile,tax,addLaw,cut,Family.avg_bind,Family.avg_map,swap]
  linarith only [a]

#print axioms h_nonneg
#print axioms profile_nonneg
#print axioms profile_top
#print axioms h_cut
#print axioms profile_cut
#print axioms point_fresh
#print axioms tax_inf_le
#print axioms profile_sum_le
#print axioms h_cut_sum
end Dense50
