module

public import Quad.Result

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public noncomputable section
open Module
open scoped Pointwise
namespace Quad

namespace Prescribed

open Iteration

variable {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  {q : V → Dual F U} {B : Family F U V} {a : V}
  {S : Submodule F U} {H : Submodule F V}

/-- At the chosen solution the constant term disappears, so the equations
with parameters in S give a linear map from H to the dual of S. -/
private def linearPart (hq : Polar q B) (ha : a ∈ zeros q) (hv : Vanish B S H) :
    H →ₗ[F] Dual F S where
  toFun := reduced q a S H
  map_add' := by
    intro x y
    ext u
    change q (a + ((x:V)+(y:V))) (u:U) = q (a+(x:V)) (u:U) + q (a+(y:V)) (u:U)
    have h := shifted_polar hq a x y u
    change q a = 0 at ha
    rw [hv u u.property x x.property y y.property, ha, LinearMap.zero_apply, add_zero,
      add_assoc] at h
    exact add_right_cancel (h.trans (twice _).symm)
  map_smul' := by
    intro c x
    change reduced q a S H (c • x) = c • reduced q a S H x
    have hc : ∀ t : F, t = 0 ∨ t = 1 := by decide
    rcases hc c with rfl | rfl
    · rw [zero_smul, zero_smul]
      ext u
      change q (a+0) (u:U) = 0
      change q a = 0 at ha
      simp [ha]
    · rw [one_smul, one_smul]

private lemma solve [FiniteDimensional F U] [FiniteDimensional F V]
    (hq : Polar q B) (ha : a ∈ zeros q) (hv : Vanish B S H) :
    ∃ K : Submodule F V, cod K ≤ cod H + finrank F S ∧
      ∀ x ∈ K, ∀ u ∈ S, q (a+x) u = 0 := by
  let f := linearPart hq ha hv
  have hker : cod f.ker ≤ finrank F S := by
    have h : cod f.ker ≤ finrank F (Dual F S) :=
      f.quotKerEquivRange.finrank_eq.le.trans f.range.finrank_le
    simpa using h
  refine ⟨f.ker.map H.subtype, ?_, ?_⟩
  · rw [lift_cod]
    omega
  · rintro _ ⟨x,hx,rfl⟩ u hu
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hx) ⟨u,hu⟩

private lemma run (b : ℕ) :
    ∀ (U V : Type) [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
      [FiniteDimensional F U] [FiniteDimensional F V]
      (q : V → Dual F U) (B : Family F U V), finrank F U ≤ b → Polar q B →
      ∀ a ∈ zeros q, ∃ H : Submodule F V, cod H ≤ 13 * finrank F U ∧
        (zeros q ∩ coset a H) + (zeros q ∩ coset a H) + (zeros q ∩ coset a H) = coset a H := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro U V _ _ _ _ _ _ q B hr hq a ha
    by_cases hfat : fat (zeros q)
    · have htop : coset a (⊤ : Submodule F V) = Set.univ := by
        ext z
        simp [coset]
      refine ⟨⊤, ?_, ?_⟩
      · rw [cod, Submodule.finrank_quotient]
        simp
      · rw [htop, Set.inter_univ]
        exact Set.eq_univ_of_forall hfat
    obtain ⟨S,H,hcod,hv⟩ := quadratic_pencil U V q B hq hfat
    obtain ⟨K,hcost,hK⟩ := solve hq ha hv
    obtain ⟨D,hD⟩ := S.exists_isCompl
    have hdim := Submodule.finrank_add_eq_of_isCompl hD
    have hlt : finrank F D < b := by omega
    have he : zeros (reduced q a D K) = slice (zeros q) a K := reduced_zeros hD hK
    have hz : (0 : K) ∈ zeros (reduced q a D K) := by
      rw [he]
      change q (a+0) = 0
      rw [add_zero]
      exact ha
    obtain ⟨J,hJ,ht⟩ := ih (finrank F D) hlt D K (reduced q a D K)
      (restrictFamily B D K) le_rfl (reduced_polar hq a D K) 0 hz
    refine ⟨J.map K.subtype, ?_, ?_⟩
    · rw [lift_cod]
      omega
    · rw [he] at ht
      have hc := shift_inter (zeros q) a (0 : K) J
      have hs : shift a K 0 = a := by simp [shift]
      rw [hs] at hc
      rw [← hc, shift_sum, ht, shift_coset, hs]

end Prescribed

/-- Every prescribed solution lies in an affine slice of codimension at most
thirteen times the parameter dimension whose solution set fills the slice
under threefold addition. -/
theorem prescribed {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [FiniteDimensional F U] [FiniteDimensional F V]
    (q : V → Module.Dual F U) (B : Family F U V) (hq : Polar q B) {a : V}
    (ha : a ∈ zeros q) :
    ∃ H : Submodule F V, cod H ≤ 13 * Module.finrank F U ∧
      (zeros q ∩ coset a H) + (zeros q ∩ coset a H) + (zeros q ∩ coset a H) = coset a H :=
  Prescribed.run (finrank F U) U V q B le_rfl hq a ha

end Quad

#print axioms Quad.prescribed

