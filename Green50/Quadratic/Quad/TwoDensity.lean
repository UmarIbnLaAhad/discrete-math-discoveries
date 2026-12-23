module
public import Quad.TwoIter
public import Quad.TwoIterDensity

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Module
open scoped Pointwise
namespace Quad

/-- Every nonempty binary quadratic variety of density α has a linear
subspace of codimension at most 108/α² in its double sumset. -/
theorem two_density {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [FiniteDimensional F U] [FiniteDimensional F V]
    (q : V → Dual F U) (B : Family F U V) (hq : Polar q B) (ha : (zeros q).Nonempty) :
    ∃ H : Submodule F V, (cod H:ℝ) ≤ 108*((Nat.card V:ℝ)/(zeros q).ncard)^2 ∧
      (H : Set V) ⊆ zeros q + zeros q :=
  TwoIter.compose two_regular_case q B hq ha

end Quad

#print axioms Quad.two_density

