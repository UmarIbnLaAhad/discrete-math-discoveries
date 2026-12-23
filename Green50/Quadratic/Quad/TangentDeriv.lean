module

public import Quad.Ext
public import Mathlib.FieldTheory.SeparablyGenerated
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.LinearAlgebra.TensorProduct.Basis

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

open Finset Module
namespace Quad.Ext

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Given a separating transcendence basis, the module of differentials
is obtained from the polynomial differentials by extending scalars. -/
private theorem differential_basis {L T : Type} [Field L] [Algebra F L]
    (b : T → L) (hi : AlgebraicIndependent F b)
    (hs : Algebra.IsSeparable (IntermediateField.adjoin F (Set.range b)) L) :
    Nonempty (Basis T L (KaehlerDifferential F L)) := by
  let R := MvPolynomial T F
  let A := Algebra.adjoin F (Set.range b)
  let M := IntermediateField.adjoin F (Set.range b)
  let : Algebra R M :=
    ((algebraMap A M).comp hi.aevalEquiv.toRingEquiv.toRingHom).toAlgebra
  let : Algebra R L := (MvPolynomial.aeval b).toRingHom.toAlgebra
  have : IsScalarTower F R L :=
    .of_algebraMap_eq fun r => ((MvPolynomial.aeval b).commutes r).symm
  have : IsScalarTower R M L :=
    .of_algebraMap_eq fun p => (hi.algebraMap_aevalEquiv p).symm
  have : IsFractionRing R M :=
    IsFractionRing.of_ringEquiv_left hi.aevalEquiv.toRingEquiv (fun _ => rfl)
  have : Algebra.FormallyEtale R M :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallyEtale M L := Algebra.FormallyEtale.of_isSeparable M L
  have : Algebra.FormallyEtale R L := Algebra.FormallyEtale.comp R M L
  exact ⟨((KaehlerDifferential.mvPolynomialBasis F T).baseChange L).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale F R L)⟩

/-- The differentials of any set of field generators span. -/
private theorem differential_span {I L : Type} [Field L] [Algebra F L]
    (a : I → L) (ha : IntermediateField.adjoin F (Set.range a) = ⊤) :
    Submodule.span L (Set.range (fun i => KaehlerDifferential.D F L (a i))) = ⊤ := by
  let d := KaehlerDifferential.D F L
  let V := Submodule.span L (Set.range (fun i => d (a i)))
  apply top_le_iff.mp
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ IntermediateField.adjoin F (Set.range a) := by rw [ha]; exact trivial
  refine IntermediateField.adjoin_induction F (motive := fun y _ => d y ∈ V)
    ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i,rfl⟩
  · intro c
    rw [d.map_algebraMap]
    exact V.zero_mem
  · intro y z _ _ hy hz
    rw [map_add]
    exact V.add_mem hy hz
  · intro y _ hy
    rw [d.leibniz_inv]
    exact V.smul_mem _ hy
  · intro y z _ _ hy hz
    rw [d.leibniz]
    exact V.add_mem (V.smul_mem _ hz) (V.smul_mem _ hy)

/-- Choose coordinate derivations on a subset of the original generators.
These coordinates need not coincide with the algebraically independent ones. -/
theorem tangent_deriv {I L : Type} [Fintype I] [DecidableEq I] [Field L] [Algebra F L]
    [Algebra.EssFiniteType F L] (a : I → L)
    (ha : IntermediateField.adjoin F (Set.range a) = ⊤) (S : Finset I)
    (hi : AlgebraicIndependent F (fun i : ↥S => a i.val)) :
    ∃ T : Finset I, S.card ≤ T.card ∧ ∃ d : ↥T → Derivation F L L,
      ∀ i j : ↥T, d i (a j.val) = if i = j then 1 else 0 := by
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField F L
  have hcard : S.card ≤ s.card := by
    have h := hi.cardinalMk_le_trdeg.trans_eq hs.cardinalMk_eq_trdeg.symm
    simpa only [Cardinal.mk_fintype, Fintype.card_coe, Nat.cast_le] using h
  obtain ⟨b⟩ := differential_basis ((↑) : ↥s → L) hs.1 (by convert! hsep <;> simp)
  let v := fun i => KaehlerDifferential.D F L (a i)
  obtain ⟨T, -, -, hsp, hind⟩ := exists_linearIndepOn_extension (linearIndepOn_empty L v)
    (Set.empty_subset (Set.univ : Set I))
  lift T to Finset I using T.toFinite
  rw [Set.image_univ] at hsp
  have hsT : ⊤ ≤ Submodule.span L (Set.range (fun i : ↥T => v i.val)) := by
    rw [← differential_span a ha, Submodule.span_le]
    simpa only [Set.image_eq_range] using! hsp
  let e : Basis (↥T) L (KaehlerDifferential F L) := Basis.mk hind hsT
  refine ⟨T, hcard.trans ?_, fun i =>
    KaehlerDifferential.linearMapEquivDerivation F L (e.coord i), ?_⟩
  · have h := (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis e)
    simpa only [Fintype.card_coe] using h.le
  · intro i j
    change e.coord i (v j.val) = _
    rw [← show e j = v j.val from Basis.mk_apply _ _ _, Basis.coord_apply, Basis.repr_self_apply]
    simp only [eq_comm]

end Quad.Ext

