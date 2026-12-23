module
public import Dense50.Intrinsic
/-! Subgroups give the converse to the data processing estimate. The
fixed-law uniform bound can then be sharpened relative to a single quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family
variable {P Q : LawFam G} {S T U : Flat G} {l : ℝ}

def spaceLaw (T : Flat G) : Point G := (uni T).image Subtype.val

lemma space_entropy (T : Flat G) : (spaceLaw T).ent = cap T :=
  (H_push_inj (fun x : T => (x:G)) Subtype.val_injective _).trans (ent_uni T)

lemma space_fits (ht : T ≤ S) : (spaceLaw T).within S := by
  intro x y hx hy
  obtain ⟨u,_,rfl⟩ := (push_pos_iff (uni T).law (fun a : T => (a:G)) x).mp hx
  obtain ⟨v,_,rfl⟩ := (push_pos_iff (uni T).law (fun a : T => (a:G)) y).mp hy
  exact ht (T.sub_mem u.2 v.2)

lemma space_quotient (T : Flat G) :
    (spaceLaw T).proj T = unitLaw (G ⧸ T) := by
  ext c
  change push T.mkQ (push (fun a : T => (a:G)) (uni T).p) c = _
  rw [push_comp]
  have eq (a : T) : T.mkQ a.val = 0 :=
    (Submodule.Quotient.mk_eq_zero T).mpr a.2
  simp only [push,Function.comp_apply,eq]
  by_cases e : c = 0
  · subst c; simp only [ite_true,(uni T).law.2,unitLaw]
  · simp [unitLaw,e,Ne.symm e]

lemma unchanged (P : LawFam G) (S T : Flat G) :
    profile S (addLaw P (Family.pure (spaceLaw T))) T = profile S P T := by
  have e (p : Point G) : (p.plus (spaceLaw T)).proj T = p.proj T := by
    rw [Point.proj_plus,space_quotient,Point.plus_comm,unit_plus]
  simp only [profile,addLaw,avg_bind,avg_pure,avg_map,e]

theorem converse (d : ∀ Q : LawFam G, Fits Q S → h S (addLaw P Q) ≤ l*h S Q) :
    Spread S P l := by
  intro T ht
  have a := d _ (pure_fit (space_fits ht))
  rw [show h S (Family.pure (spaceLaw T))=tax S T by
    rw [h,avg_pure,loss,space_entropy,tax]] at a
  rw [←unchanged P S T]
  exact (prof_le _ _ _).trans a

omit [DecidableEq G] in
lemma pure_res (T : Flat G) (p : Point G) :
    residual T p = h T (cut (Family.pure p) T) := by rw [residual_cut,avg_pure]

lemma h_pair (T : Flat G) (x y : Point G) :
    h T (addLaw (Family.pure x) (Family.pure y)) = h T (Family.pure (x+y)) := by
  simp only [h,addLaw,avg_bind,avg_pure,avg_map,add_eq_plus]

lemma prof_pair (S T : Flat G) (x y : Point G) :
    profile S (addLaw (Family.pure x) (Family.pure y)) T =
      profile S (Family.pure (x+y)) T := by
  simp only [profile,addLaw,avg_bind,avg_pure,avg_map,add_eq_plus]

lemma channel_refine (x : Point G) (pl : 0 < l)
    (c : ∀ y : Point G, residual T (x+y) ≤ l*loss ⊤ y) :
    ∃ U, tax ⊤ U ≤ 2*tax ⊤ T ∧ Spread U (cut (Family.pure x) U) (2*l) := by
  let X := Family.pure x
  have hX : Fits X ⊤ := pure_fit (fun _ _ _ _ => Submodule.mem_top)
  let f (V : Flat G) := profile ⊤ X V - 2*l*tax ⊤ V
  obtain ⟨U,hu,k⟩ := peak T f
  refine ⟨U,?_,?_⟩
  · have a := c (spaceLaw U)
    rw [pure_res,h_cut _ ⊤,←h_pair,←prof_pair,loss,space_entropy] at a
    have g := k T le_rfl
    unfold f at g
    let Y := Family.pure (spaceLaw U)
    have u := (prof_le ⊤ U (addLaw X Y))
    unfold Y at u
    rw [unchanged] at u
    have z := profile_sum_le ⊤ T X Y
    change h ⊤ (addLaw X Y) - profile ⊤ (addLaw X Y) T ≤ l*tax ⊤ U at a
    apply le_of_mul_le_mul_left _ pl
    change profile ⊤ X U ≤ h ⊤ (addLaw X Y) at u
    linarith only [a,u,g,z]
  · intro V hv
    have b := k V (hv.trans hu)
    unfold f at b
    rw [tax_add ⊤ U V] at b
    rw [profile_cut _ ⊤ hv]
    change profile ⊤ X V - profile ⊤ X U ≤ _
    linarith only [b]

lemma pair_cut (x y : Point G) (T : Flat G) :
    residual T (x+y) ≤ h T (addLaw (cut (Family.pure x) T) (cut (Family.pure y) T)) := by
  rw [pure_res,h_cut _ ⊤,←h_pair,←prof_pair]
  exact sub_le_iff_le_add'.mpr (h_cut_sum ⊤ T (Family.pure x) (Family.pure y))

#print axioms converse
#print axioms channel_refine
end Dense50
