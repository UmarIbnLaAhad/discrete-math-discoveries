module
public import Quad.TagFull
public import Quad.TwoDensity

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Module
open scoped Pointwise
namespace Quad

variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- The twofold bound stated directly for arbitrary quadratic varieties. -/
theorem two_variety {A : Set V} (h : Variety A) (ha : A.Nonempty) :
    ∃ H : Submodule F V, (cod H:ℝ) ≤ 108*((Nat.card V:ℝ)/A.ncard)^2 ∧
      (H : Set V) ⊆ A + A := by
  classical
  obtain ⟨S,hs,rfl⟩ := h
  let : Finite V := Module.finite_of_finite F
  let : Fintype ↥S := Fintype.ofFinite _
  let f : S → V → F := fun i => i.val
  obtain ⟨B,hb,he⟩ := system_form f (fun i => hs i.val i.property)
  have eq : zeros (combined f) = {x | ∀ g ∈ S, g x = 0} := by
    rw [he]; ext x; simp [f]
  rw [← eq] at ha ⊢
  exact two_density _ B hb ha

/-- The tenfold sumset question for this class of inputs. Equal pairs
are allowed in every sumset. -/
theorem ten_variety {A : Set V} (h : Variety A) (ha : A.Nonempty) :
    ∃ H : Submodule F V, (cod H:ℝ) ≤ 29 * Real.logb 2 ((Nat.card V:ℝ) / A.ncard) ∧
      (H : Set V) ⊆ A+A+A+A+A+A+A+A+A+A := by
  obtain ⟨H,hc,hh⟩ := (polynomial_bogolyubov h ha).2
  obtain ⟨a,ha⟩ := ha
  have ht : a+a = 0 := by
    rw [← two_smul F,show (2:F)=0 by decide,zero_smul]
  have pad (S : Set V) : S ⊆ S+A+A := by
    intro v hv
    exact Set.mem_add.mpr ⟨_,Set.mem_add.mpr ⟨_,hv,a,ha,rfl⟩,a,ha,
      by rw [add_assoc,ht,add_zero]⟩
  exact ⟨H,hc,((hh.trans (pad _)).trans (pad _)).trans (pad _)⟩

end Quad
#print axioms Quad.polynomial_bogolyubov
#print axioms Quad.ten_variety
#print axioms Quad.given_solution
#print axioms Quad.two_variety
#print axioms Quad.Cycle.graph_codim
#print axioms Quad.Cycle.quadratic_counterexamples
