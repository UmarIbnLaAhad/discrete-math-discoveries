module

public import Quad.Tensor

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

open Module
open scoped Classical
namespace Quad

variable {I K : Type} [Fintype I] [Field K]

/-- The weighted flag with strict upper threshold. -/
def cut (e : Basis I K (I → K)) (f : I → ℝ) (t : ℝ) : Submodule K (I → K) :=
  Submodule.span K (e '' {i | f i < t})

/-- Extending a basis of S gives a two-level weighted flag. -/
theorem basis_cut (S : Submodule K (I → K)) :
    ∃ e : Basis I K (I → K), cut e (fun i => if e i ∈ S then 0 else 1) 1 = S := by
  let a := Basis.ofVectorSpace K S
  let b := a.sumQuot (Basis.ofVectorSpace K ((I → K) ⧸ S))
  let σ := b.indexEquiv (Pi.basisFun K I)
  let e := b.reindex σ
  refine ⟨e,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change e i ∈ S
    by_contra nh
    simp [nh] at hi
  · have hspan : Submodule.span K (Set.range (S.subtype ∘ a)) = S := by
      rw [Set.range_comp,Submodule.span_image,a.span_eq,Submodule.map_subtype_top]
    apply le_trans hspan.ge
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    have he : e (σ (Sum.inl i)) = S.subtype (a i) := by
      simp [e,b]
    refine ⟨σ (Sum.inl i),?_,he⟩
    simp [he]

end Quad

#print axioms Quad.basis_cut
