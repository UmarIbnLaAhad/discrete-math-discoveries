module
public import Quad.TwoIterBase
public import Quad.TwoRegular

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Module
open scoped Pointwise
namespace Quad

theorem two_regular_case : TwoIter.RegularCase := by
  intro U V _ _ _ _ _ _ q B hp h₀ hr
  exact two_regular q B hp h₀ hr

/-- Restrict to the polar radical of one low-rank equation and remove
that coefficient direction. A regular family terminates the iteration. -/
theorem two_iter {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [FiniteDimensional F U] [FiniteDimensional F V] (q : V → Module.Dual F U)
    (B : Family F U V) (hq : Polar q B) (ha : (zeros q).Nonempty) :
    ∃ H : Submodule F V, cod H ≤ 5*(Module.finrank F U)^2 + 2^Module.finrank F U ∧
      (H : Set V) ⊆ zeros q + zeros q := by
  exact TwoIter.induction_bound two_regular_case (finrank F U) U V q B rfl hq ha

end Quad

#print axioms Quad.two_iter

