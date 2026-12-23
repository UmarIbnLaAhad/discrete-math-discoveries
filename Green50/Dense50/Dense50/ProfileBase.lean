module

public import Dense50.Operations
public import Dense50.MartonFinite
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
/-! Elementary bounds on the entropy and projected entropy of coset-supported laws. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]
variable {p q : Point G} {P Q : LawFam G} {S T U : Flat G}


omit [DecidableEq G] in
private lemma cap_rank (W : Flat G) :
    cap W = (Module.finrank (ZMod 2) W : ℝ) * Real.log 2 := by
  rw [cap, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
    Nat.cast_pow, Real.log_pow]
  norm_num

omit [DecidableEq G] in
theorem tax_inf_le (hu : U ≤ S) (ht : T ≤ S) :
    tax U (U ⊓ T) ≤ tax S T := by
  have c : cap (U ⊔ T) + cap (U ⊓ T) = cap U + cap T := by
    simp only [cap_rank,← add_mul,← Nat.cast_add,Submodule.finrank_sup_add_finrank_inf_eq]
  have b : cap (U ⊔ T) ≤ cap S := by
    have k := Submodule.finrank_mono (sup_le hu ht)
    rw [cap_rank,cap_rank]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k)
      (Real.log_nonneg (by norm_num))
  unfold tax
  linarith only [b,c]

omit [DecidableEq G] in
lemma cap_map (ht : T ≤ S) : cap (S.map T.mkQ) = tax S T := by
  have e : Nat.card S = Nat.card (S.map T.mkQ) * Nat.card T := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := G ⧸ S))
    rw [← Submodule.card_eq_card_quotient_mul_card S,
        mul_right_comm,Submodule.card_quotient_mul_card_quotient S T ht,
        mul_comm, ← Submodule.card_eq_card_quotient_mul_card T]
  simp only [Nat.card_eq_fintype_card] at e
  rw [tax,cap,cap,cap,e,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  ring

lemma Point.ent_le_cap (hp : p.within S) : p.ent ≤ cap S := by
  obtain ⟨x, hx⟩ := p.law.positive_point
  let f : G → S := fun y => if h : y-x ∈ S then ⟨y-x,h⟩ else 0
  have key (z : G) (hz : 0 < p.p z) : (f z).val = z-x := by
    simp [f,hp z x hz hx]
  have a : H (push id p.p) ≤ H (push f p.p) := by
    apply H_coarsen p.law
    intro y z hy hz e
    have j := congrArg Subtype.val e
    rw [key y hy, key z hz] at j
    exact sub_left_inj.mp j
  rw [push_id'] at a
  exact a.trans (H_le_card (p.law.pushforward f))

omit [DecidableEq G] in
lemma Point.ent_proj_le (hp : p.within S) (ht : T ≤ S) :
    (p.proj T).ent ≤ tax S T := by
  have hf : (p.proj T).within (S.map T.mkQ) := by
    intro x y hx hy
    obtain ⟨u,hu,rfl⟩ := (push_pos_iff p.law T.mkQ x).mp hx
    obtain ⟨v,hv,rfl⟩ := (push_pos_iff p.law T.mkQ y).mp hy
    exact ⟨u-v,hp u v hu hv,map_sub T.mkQ _ _⟩
  rw [← cap_map ht]
  exact Point.ent_le_cap hf

theorem h_nonneg (pfit : Fits P S) : 0 ≤ h S P := by
  have e : P.avg (fun _ => 0) ≤ P.avg (loss S) :=
    P.avg_le (fun i hi => sub_nonneg.mpr (Point.ent_le_cap (pfit i hi)))
  rwa [Family.avg_const] at e

omit [DecidableEq G] in
theorem profile_nonneg (hp : Fits P S) (ht : T ≤ S) :
    0 ≤ profile S P T := by
  refine sub_nonneg.mpr ?_
  have e : P.avg (fun x => (x.proj T).ent) ≤ P.avg (fun _ => tax S T) :=
    P.avg_le (fun i hi => Point.ent_proj_le (hp i hi) ht)
  rwa [Family.avg_const] at e

omit [DecidableEq G] in
theorem profile_top (hp : Fits P S) :
    profile S P S = 0 := by
  refine le_antisymm ?_ (profile_nonneg hp le_rfl)
  have a : P.avg (fun _ => 0) ≤ P.avg (fun p => (p.proj S).ent) :=
    P.avg_le (fun i _ => entropy_nonneg ((P.val i).proj S).law)
  rw [Family.avg_const] at a
  rw [profile,tax,sub_self]
  exact sub_nonpos.mpr a
