module
public import Quad.System
public import Quad.Cycle

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Finset Module
open scoped Pointwise
namespace Quad
variable {V : Type} [AddCommGroup V] [Module F V]

private def outer (l m : Dual F V) : V →ₗ[F] V →ₗ[F] F where
  toFun x := l x • m
  map_add' x y := by simp [add_smul]
  map_smul' x y := by simp [mul_smul]

private theorem switch (b l : Dual F V) :
    IsQuadratic (fun z => (1+b z)*l z) :=
  ⟨0,l,outer b l,fun z => by simp [outer,add_mul]⟩

namespace Cycle

variable {r t : ℕ}
abbrev Tagged (r t : ℕ) := F × Domain r t × Vec r

private def bit : Dual F (Tagged r t) := LinearMap.fst F _ _

private def getY (i : Fin r) : Dual F (Tagged r t) where
  toFun z := z.2.2 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def getX (J : Blocks r (2*t+1)) (i : Pos t) : Dual F (Tagged r t) where
  toFun z := z.2.1 J i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem graph_quad (lab : Labels r t) (j : Fin r) :
    IsQuadratic (fun z : Tagged r t => z.2.2 j + Q lab z.2.1 j) := by
  let term (J : Blocks r (2*t+1)) (i : Pos t) :=
    if label lab J i = j then outer (getX J i) (getX J (i+1)) else 0
  refine ⟨0,getY j,∑ J, ∑ i, term J i,?_⟩
  intro z
  rw [zero_add]
  change z.2.2 j + _ = z.2.2 j + _
  congr 1
  simp only [Q,Vec,Finset.sum_apply,LinearMap.sum_apply]
  refine sum_congr rfl fun J _ => sum_congr rfl fun i _ => ?_
  by_cases h : label lab J i = j
  · simp [term,h,outer,getX]
  · simp [term,h]

theorem tag_variety (lab : Labels r t) : Variety (tag lab) := by
  let S := {f : Tagged r t → F | IsQuadratic f ∧ ∀ z ∈ tag lab, f z = 0}
  refine ⟨S,fun f hf => hf.1,?_⟩
  ext z
  constructor
  · exact fun h f hf => hf.2 z h
  · intro hz
    refine (mem_tag_iff lab z.1 z.2.1 z.2.2).mpr ⟨?_,?_,?_⟩
    · intro J i
      refine hz _ ⟨switch bit (getX J i),?_⟩
      rintro ⟨b,x,y⟩ h
      exact ((mem_tag_iff lab b x y).mp h).1 J i
    · intro j
      refine hz _ ⟨switch bit (getY j),?_⟩
      rintro ⟨b,x,y⟩ h
      exact ((mem_tag_iff lab b x y).mp h).2.1 j
    · funext j
      have hval : z.2.2 j + Q lab z.2.1 j = 0 := by
        refine hz _ ⟨graph_quad lab j,?_⟩
        rintro ⟨b,x,y⟩ h
        change y j + Q lab x j = 0
        rw [((mem_tag_iff lab b x y).mp h).2.2,twice]
      exact add_right_cancel (hval.trans (twice _).symm)

/-- The threefold linear obstruction belongs to the very class of sets
for which the fourfold theorem holds. -/
theorem quadratic_counterexamples (t : ℕ) (ht : 1 ≤ t) :
    ∃ A : Set (Tagged (6*t+2) t), Variety A ∧ 0 ∈ A ∧
      1 / (2:ℝ)^(6*t+3) ≤ (A.ncard:ℝ)/Nat.card (Tagged (6*t+2) t) ∧
      ∀ L : Submodule F (Tagged (6*t+2) t), (L : Set _) ⊆ A+A+A →
        6*t+2 + 2^(t+1) ≤ cod L :=
  ⟨_,tag_variety (defaultLabels (6*t+2) t),exponential_three t ht⟩

end Cycle
end Quad
#print axioms Quad.Cycle.quadratic_counterexamples
