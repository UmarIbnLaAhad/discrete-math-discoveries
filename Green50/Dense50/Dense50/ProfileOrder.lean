module

public import Dense50.Profile
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The logarithmic index is modular. The conditional deficiency is
submodular, by subadditivity inside every fibre of the common projection. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
open Real Sharp.FB
open scoped Classical
namespace Dense50

variable {G : Type} [AddCommGroup G] [Fintype G] [Module (ZMod 2) G]

private lemma capacity_eq (T : Flat G) :
    cap T = (Module.finrank (ZMod 2) T : ℝ) * Real.log 2 := by
  rw [cap, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Nat.cast_pow, Real.log_pow]
  norm_num

theorem tax_strict {T U : Flat G} (lt : T < U) :
    tax ⊤ U < tax ⊤ T := by
  unfold tax
  apply sub_lt_sub_left
  rw [capacity_eq, capacity_eq]
  exact mul_lt_mul_of_pos_right
    (Nat.cast_lt.mpr (Submodule.finrank_lt_finrank_of_lt lt)) (Real.log_pos (by norm_num))

theorem tax_modular (T U : Flat G) :
    tax ⊤ (T ⊓ U) + tax ⊤ (T ⊔ U) = tax ⊤ T + tax ⊤ U := by
  have e : cap (T ⊔ U) + cap (T ⊓ U) = cap T + cap U := by
    simp only [capacity_eq, ← add_mul, ← Nat.cast_add, Submodule.finrank_sup_add_finrank_inf_eq]
  unfold tax
  linarith only [e]

private lemma joint_proj_bound (p : Point G) (T U : Flat G) :
    (p.proj (T ⊓ U)).ent ≤ (p.proj T).ent + (p.proj U).ent := by
  let f : G → (G ⧸ T) × (G ⧸ U) := fun x => (T.mkQ x, U.mkQ x)
  have c : (p.proj (T ⊓ U)).ent ≤ H (push f p.p) := by
    apply H_coarsen p.law f
    intro x y _ _ he
    exact (Submodule.Quotient.eq _).mpr
      ⟨(Submodule.Quotient.eq T).mp (congrArg Prod.fst he),
       (Submodule.Quotient.eq U).mp (congrArg Prod.snd he)⟩
  have e := H_subadd (p.law.pushforward f)
  rw [push_comp, push_comp] at e
  exact c.trans e

private lemma proj_submodular (p : Point G) (T U : Flat G) :
    (p.proj (T ⊓ U)).ent + (p.proj (T ⊔ U)).ent ≤ (p.proj T).ent + (p.proj U).ent := by
  have e : (p.fibers (T ⊔ U)).avg (fun x => (x.proj (T ⊓ U)).ent) ≤
      (p.fibers (T ⊔ U)).avg (fun x => (x.proj T).ent + (x.proj U).ent) :=
    Family.avg_le _ fun i _ => joint_proj_bound _ T U
  rw [Family.avg_add,
      p.proj_fibers (show T ⊓ U ≤ T ⊔ U from inf_le_left.trans le_sup_left),
      p.proj_fibers le_sup_left, p.proj_fibers le_sup_right] at e
  linarith only [e]

theorem cut_submodular (P : LawFam G) (T U : Flat G) :
    h (T ⊓ U) (cut P (T ⊓ U)) + h (T ⊔ U) (cut P (T ⊔ U)) ≤
      h T (cut P T) + h U (cut P U) := by
  have a : P.avg (fun p => (p.proj (T ⊓ U)).ent + (p.proj (T ⊔ U)).ent) ≤
      P.avg (fun p => (p.proj T).ent + (p.proj U).ent) :=
    Family.avg_le _ fun i _ => proj_submodular _ T U
  rw [Family.avg_add, Family.avg_add] at a
  simp only [h_cut P ⊤, profile]
  linarith only [a,tax_modular T U]

#print axioms tax_strict
#print axioms tax_modular
#print axioms cut_submodular

end Dense50
