module
public import Cubic.Divided
public import Cubic.Quantitative
import all Quad.Boolean

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

open Finset Quad Quad.Ext
namespace Cubic
variable {J : Type} [LinearOrder J]

def indices (es : List (Edge J)) : Finset ℕ := by
  classical
  exact (range (es.length+1)).filter (fun k => power es k ≠ 0)

theorem mem_indices (es : List (Edge J)) (k : ℕ) :
    k ∈ indices es ↔ power es k ≠ 0 := by
  classical
  rw [indices,mem_filter,mem_range]
  exact ⟨fun h => h.2, fun h => ⟨by
    by_contra! h'
    exact h (power_above es k (by omega)), h⟩⟩

theorem indices_nonempty (es : List (Edge J)) : (indices es).Nonempty := by
  refine ⟨0,(mem_indices es _).mpr ?_⟩
  intro h
  have hh := congrFun h ∅
  simp [power, unitForm] at hh

/-- Largest index of a nonzero divided power, measured in the binary exterior algebra. -/
def size (es : List (Edge J)) : ℕ := (indices es).max' (indices_nonempty es)

theorem top_nonzero (es : List (Edge J)) : power es (size es) ≠ 0 :=
  (mem_indices es _).mp (max'_mem _ _)

theorem past_top (es : List (Edge J)) {r : ℕ} (h : size es < r) : power es r = 0 := by
  by_contra hh
  exact (not_le.mpr h) (le_max' _ _ ((mem_indices es _).mpr hh))

variable [Fintype J]

theorem top_cycle (es : List (Edge J)) (i : J) :
    step (polar es i) (power es (size es)) = 0 := by
  rw [← power_contract,past_top es (Nat.lt_succ_self _),map_zero]

theorem power_class (es : List (Edge J)) :
    bad (3 * size es) (universal (polar es)) := by
  refine ⟨fun s => MvPolynomial.C (power es (size es) s), ?_,
    Quad.Ext.Boolean.universal_cycle (polar es) _ (top_cycle es),
    Quad.Ext.Boolean.not_boundary (polar es) _ (top_nonzero es)⟩
  intro s hs
  change (MvPolynomial.C (power es (size es) s) : MvPolynomial J F) = 0
  rw [power_small es (size es) s hs,map_zero]

theorem rectangle_extension (es : List (Edge J)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (_ : IsAlgClosed K) (_ : CharP K 2)
      (S H : Submodule K (J → K)), cod S + cod H ≤ 6 * size es ∧ Rect (polar es) S H H := by
  simpa only [← Nat.mul_assoc] using of_bad _ (alt_polar es) (power_class es)

end Cubic
#print axioms Cubic.top_cycle
#print axioms Cubic.power_class
#print axioms Cubic.rectangle_extension
