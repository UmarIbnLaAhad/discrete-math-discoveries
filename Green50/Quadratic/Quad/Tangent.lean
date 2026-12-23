module

public import Quad.Ext
public import Quad.TangentDeriv
public import Quad.TangentMatrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

namespace Quad.Ext

/-- A low-rank specialization with sufficiently many independent parameters
produces a common isotropic subspace for a family of coefficient directions. -/
theorem tangent_bound {I J K : Type} [Fintype I] [Fintype J] [LinearOrder J]
    [Field K] [Algebra F K] [CharP K 2] [IsAlgClosed K]
    (B : T3 I J) (ha : AltArray B) (a : I → K) (S : Finset I)
    (hi : AlgebraicIndependent F (fun i : ↥S => a i.val))
    (hr : rankMat (matrix B a) < 4*S.card) : UniformBound K B := by
  classical
  let L := IntermediateField.adjoin F (Set.range a)
  let b : I → L := fun i => ⟨a i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  have hb : IntermediateField.adjoin F (Set.range b) = ⊤ := by
    apply IntermediateField.map_injective L.val
    rw [IntermediateField.adjoin_map, IntermediateField.map_top,
      IntermediateField.fieldRange_val, ← Set.range_comp]
    rfl
  have hi' : AlgebraicIndependent F (fun i : ↥S => b i.val) :=
    AlgebraicIndependent.of_comp L.val hi
  have : Algebra.EssFiniteType F L :=
    IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_of_finite (Set.finite_range a))
  obtain ⟨T, hcard, d, hd⟩ := tangent_deriv b hb S hi'
  exact tangent_matrix B ha L b T d hd (hr.trans_le (Nat.mul_le_mul_left 4 hcard))

end Quad.Ext

#print axioms Quad.Ext.tangent_deriv
#print axioms Quad.Ext.tangent_bound

