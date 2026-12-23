module
public import Quad.Space
set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Module Finset
namespace Quad
namespace MeanIso
variable {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

/-- Restrict the two vector arguments to the same subspace. -/
def onSpace (B : Family F U V) (L : Submodule F V) : Family F U L where
  toFun u := L.subtype.dualMap.comp ((B u).domRestrict L)
  map_add' u v := by
    ext x y
    change B (u+v) x y = B u x y + B v x y
    rw [map_add]
    rfl
  map_smul' c u := by
    ext x y
    change B (c • u) x y = c • B u x y
    rw [map_smul]
    rfl

lemma onSpace_alt {B : Family F U V} (hb : IsAlt B) (L : Submodule F V) :
    IsAlt (onSpace B L) := fun u x => hb u x

private lemma left_zero {B : Family F U V} (hb : IsAlt B) (w : U)
    {x : V} (hx : x ∈ LinearMap.ker (B w)) (y : V) : B w y x = 0 := by
  have he := hb w (x+y)
  rw [map_add (B w) x y,LinearMap.add_apply,LinearMap.mem_ker.mp hx,map_add (B w y),hb w y] at he
  simpa using he

private lemma orthogonal {B : Family F U V} (hb : IsAlt B) (u w : U) :
    Submodule.map (B w) (LinearMap.ker (B u)) ≤
      (LinearMap.ker (B (u+w)) ⊔ LinearMap.ker (B w)).dualAnnihilator := by
  rintro _ ⟨x,hx,rfl⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro t ht
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp ht
  have hh := left_zero hb (u+w) hy x
  rw [map_add,LinearMap.add_apply,LinearMap.mem_ker.mp hx,zero_add] at hh
  rw [map_add,hh,left_zero hb w hz,zero_add]

variable [FiniteDimensional F V]

private lemma map_nullity (f : V →ₗ[F] Dual F V) (A : Submodule F V) :
    finrank F ↥(Submodule.map f A) + finrank F ↥(A ⊓ LinearMap.ker f) = finrank F A := by
  have h := (f.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,← Submodule.finrank_map_subtype_eq A,
    LinearMap.ker_domRestrict,Submodule.map_comap_eq,Submodule.range_subtype] at h
  exact h

private lemma rank_on (B : Family F U V) (u : U) (L : Submodule F V) :
    finrank F (LinearMap.range (onSpace B L u)) + finrank F ↥(LinearMap.ker (B u) ⊓ L)
      ≤ finrank F L := by
  have sub : LinearMap.ker (B u) ⊓ L ≤ Submodule.map L.subtype (LinearMap.ker (onSpace B L u)) := by
    intro x hx
    refine ⟨⟨x,hx.2⟩,?_,rfl⟩
    apply LinearMap.mem_ker.mpr
    ext y
    change B u x y = 0
    rw [LinearMap.mem_ker.mp hx.1]
    rfl
  have le := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at le
  exact (Nat.add_le_add_left le _).trans_eq (onSpace B L u).finrank_range_add_finrank_ker

/-- The two radicals project to mutually orthogonal spaces modulo ker B_w.
Rank-nullity gives the required estimate without choosing a complement. -/
theorem pair_rank {B : Family F U V} (hb : IsAlt B) (u w : U) :
    2 * finrank F (LinearMap.range (onSpace B (LinearMap.ker (B w)) u)) +
      cod (LinearMap.ker (B w)) ≤
      finrank F (LinearMap.range (B u)) + finrank F (LinearMap.range (B (u+w))) := by
  let L := LinearMap.ker (B w)
  let M := LinearMap.ker (B u)
  let N := LinearMap.ker (B (u+w))
  have sub : N ⊓ L ≤ M ⊓ L := by
    intro x hx
    have ht := LinearMap.mem_ker.mp (show x ∈ LinearMap.ker (B (u+w)) from hx.1)
    rw [map_add,LinearMap.add_apply,LinearMap.mem_ker.mp (show x ∈ LinearMap.ker (B w)
      from hx.2),add_zero] at ht
    exact ⟨LinearMap.mem_ker.mpr ht,hx.2⟩
  have h₁ := Submodule.finrank_mono sub
  have h₂ : finrank F (Submodule.map (B w : V →ₗ[F] Dual F V) M) ≤
      finrank F (Submodule.dualAnnihilator (N ⊔ L)) :=
    Submodule.finrank_mono (orthogonal hb u w)
  have h₃ := Subspace.finrank_add_finrank_dualAnnihilator_eq (N ⊔ L)
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq N L
  have h₅ := map_nullity (B w) M
  have h₅' := h₅.symm.le.trans (Nat.add_le_add_right h₂ _)
  have h₆ := rank_on B u L
  have h₇ := (B u).finrank_range_add_finrank_ker
  have h₈ := (B (u+w)).finrank_range_add_finrank_ker
  have h₉ := L.finrank_quotient_add_finrank
  unfold cod
  unfold N M L at *
  omega

variable [Fintype U]

theorem rank_drop {B : Family F U V} (hb : IsAlt B) (w : U) :
    2 * (∑ u : U, finrank F (LinearMap.range (onSpace B (LinearMap.ker (B w)) u))) +
      cod (LinearMap.ker (B w)) * Fintype.card U ≤
    2 * ∑ u : U, finrank F (LinearMap.range (B u)) := by
  have h := sum_le_sum (s:=univ) (fun u _ => pair_rank hb u w)
  have e : (∑ u : U, finrank F (LinearMap.range (B (u+w)))) =
      ∑ u : U, finrank F (LinearMap.range (B u)) :=
    Fintype.sum_equiv (Equiv.addRight w) _ _ (fun _ => rfl)
  rw [sum_add_distrib,sum_add_distrib,e,← mul_sum,sum_const,card_univ,smul_eq_mul,
    mul_comm (Fintype.card U),← two_mul] at h
  exact h

omit [FiniteDimensional F V] [Fintype U] in
private theorem return_space (B : Family F U V) (L : Submodule F V)
    (S : Submodule F L) (hs : Vanish (onSpace B L) ⊤ S) :
    Vanish B ⊤ (S.map L.subtype) := by
  rintro u hu _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact hs u hu x hx y hy

private theorem cod_return (L : Submodule F V) (S : Submodule F L) :
    cod (S.map L.subtype) = cod S + cod L := by
  have h₁ := L.finrank_quotient_add_finrank
  have h₂ := S.finrank_quotient_add_finrank
  have h₃ := (S.map L.subtype).finrank_quotient_add_finrank
  rw [Submodule.finrank_map_subtype_eq] at h₃
  unfold cod
  omega

theorem construct (n : ℕ) (B : Family F U V) (hb : IsAlt B) (hn : finrank F V = n) :
    ∃ H : Submodule F V, cod H * Fintype.card U ≤
      2 * ∑ u : U, finrank F (LinearMap.range (B u)) ∧ Vanish B ⊤ H := by
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases h : ∀ w : U, B w = 0
    · refine ⟨⊤,?_,fun u _ x _ y _ => by rw [h];rfl⟩
      have he := (⊤ : Submodule F V).finrank_quotient_add_finrank
      rw [finrank_top] at he
      have hz : cod (⊤ : Submodule F V) = 0 := by unfold cod; omega
      rw [hz,zero_mul]
      exact Nat.zero_le _
    · push Not at h
      obtain ⟨w,hw⟩ := h
      let L := LinearMap.ker (B w)
      have hL : finrank F L < n := by
        rw [← hn]
        exact Submodule.finrank_lt (mt LinearMap.ker_eq_top.mp hw)
      obtain ⟨S,hS,hv⟩ := ih _ hL (onSpace B L) (onSpace_alt hb L) rfl
      refine ⟨S.map L.subtype,?_,return_space B L S hv⟩
      rw [cod_return,add_mul]
      exact (Nat.add_le_add_right hS _).trans (rank_drop hb w)

end MeanIso

/-- The codimension of a common isotropic space can be at most twice
the average rank of the alternating family. -/
theorem mean_iso {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [FiniteDimensional F U] [FiniteDimensional F V] [Fintype U]
    (B : Family F U V) (hb : IsAlt B) :
    ∃ H : Submodule F V, cod H * Fintype.card U ≤
      2 * ∑ u : U, finrank F (LinearMap.range (B u)) ∧ Vanish B ⊤ H :=
  MeanIso.construct _ B hb rfl

end Quad

#print axioms Quad.MeanIso.pair_rank
#print axioms Quad.MeanIso.rank_drop
#print axioms Quad.mean_iso

