module
public import Dense50.Profile
import Mathlib.LinearAlgebra.Span.Basic
/-! Projection of labelled laws onto a quotient and its further quotients. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]
variable {S T : Flat G} {P : LawFam G} {l : ℝ}

def pushFam (P : LawFam G) (T : Flat G) : LawFam (G ⧸ T) := P.map (·.proj T)
def pushFlat (S T : Flat G) : Flat (G ⧸ T) := S.map T.mkQ

-- Keep the same reference containment hypothesis as the other projection lemmas.
set_option linter.unusedVariables false in
omit [DecidableEq G] in
theorem fits_push (hp : Fits P S) (ht : T ≤ S) :
    Fits (pushFam P T) (pushFlat S T) := by
  apply Family.on_map
  intro i hi x y hx hy
  obtain ⟨u,hu,rfl⟩ := (push_pos_iff (P.val i).law T.mkQ x).mp hx
  obtain ⟨v,hv,rfl⟩ := (push_pos_iff (P.val i).law T.mkQ y).mp hy
  exact ⟨u-v,hp i hi u v hu hv,map_sub T.mkQ _ _⟩

omit [DecidableEq G] in
theorem h_push (P : LawFam G) (ht : T ≤ S) :
    h (pushFlat S T) (pushFam P T) = profile S P T := by
  rw [pushFlat,h_as_avg,cap_map ht]
  rfl

omit [DecidableEq G] in
private lemma proj_twice (p : Point G) (T : Flat G) (U : Flat (G ⧸ T)) :
    ((p.proj T).proj U).ent = (p.proj (U.comap T.mkQ)).ent := by
  change H (push U.mkQ (push T.mkQ p.p)) = H (push (U.comap T.mkQ).mkQ p.p)
  rw [push_comp]
  apply H_same p.law
  intro x y _ _
  simp only [Function.comp_def,Submodule.mkQ_apply,Submodule.Quotient.eq,
    Submodule.mem_comap]
  change _ ↔ T.mkQ (x-y) ∈ U
  rw [map_sub]
  rfl

omit [DecidableEq G] in
private lemma tax_push (ht : T ≤ S) (U : Flat (G ⧸ T)) :
    tax (pushFlat S T) U = tax S (U.comap T.mkQ) := by
  have htu : T ≤ U.comap T.mkQ := by
    intro x hx
    rw [Submodule.mem_comap,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero T).mpr hx]
    exact U.zero_mem
  have he := cap_map htu
  rw [Submodule.map_comap_eq_of_surjective T.mkQ_surjective] at he
  rw [tax,pushFlat,cap_map ht,he]
  unfold tax
  ring

omit [DecidableEq G] in
theorem spread_push (sp : Spread S P l) (ht : T ≤ S) :
    Spread (pushFlat S T) (pushFam P T) l := by
  intro U hu
  have hs : U.comap T.mkQ ≤ S := by
    have k := Submodule.comap_mono (f := T.mkQ) hu
    rw [pushFlat,Submodule.comap_map_eq,Submodule.ker_mkQ,sup_of_le_left ht] at k
    exact k
  simp only [profile, tax_push ht,pushFam,Family.avg_map,proj_twice]
  exact sp _ hs

theorem add_push (P Q : LawFam G) (T : Flat G) :
    pushFam (addLaw P Q) T = addLaw (pushFam P T) (pushFam Q T) := by
  simp only [pushFam, addLaw, Family.map, Family.bind, Function.comp_def, Point.proj_plus]
  rfl

#print axioms fits_push
#print axioms h_push
#print axioms spread_push
#print axioms add_push
end Dense50

