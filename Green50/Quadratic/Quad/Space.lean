module
public import Quad.CycleDefs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Log.Base

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

open Module
open scoped Pointwise
namespace Quad

abbrev Family (K U V : Type) [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V]
    [Module K V] := U →ₗ[K] V →ₗ[K] V →ₗ[K] K

variable {K U V : Type} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

def cod (S : Submodule K V) : ℕ := finrank K (V ⧸ S)

def IsAlt (B : Family K U V) : Prop := ∀ u x, B u x x = 0

def Vanish (B : Family K U V) (S : Submodule K U) (H : Submodule K V) : Prop :=
  ∀ u ∈ S, ∀ x ∈ H, ∀ y ∈ H, B u x y = 0

def Compress (B : Family K U V) (k : ℕ) : Prop :=
  ∃ (S : Submodule K U) (H : Submodule K V),
    cod H < k * finrank K S ∧ Vanish B S H

section Binary
variable {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

def Polar (q : V → Dual F U) (B : Family F U V) : Prop :=
  ∀ x y u, q (x+y) u + q x u + q y u + q 0 u = B u x y

def zeros (q : V → Dual F U) : Set V := {x | q x = 0}

def fat (A : Set V) : Prop := ∀ x : V, x ∈ A + A + A

def coset (x : V) (H : Submodule F V) : Set V := {y | y-x ∈ H}

def LogLoss (A : Set V) : ℝ := Real.logb 2 ((Nat.card V:ℝ) / A.ncard)

def DensityResult (A : Set V) : Prop :=
  ∃ x : V, ∃ H : Submodule F V,
    (cod H:ℝ) ≤ 29 * LogLoss A ∧
    (A ∩ coset x H).ncard * Nat.card V ≥ A.ncard * Nat.card ↥H ∧
    (A ∩ coset x H) + (A ∩ coset x H) + (A ∩ coset x H) = coset x H

def PencilStatement : Prop :=
  ∀ (U V : Type) [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [FiniteDimensional F U] [FiniteDimensional F V]
    (q : V → Dual F U) (B : Family F U V), Polar q B → ¬fat (zeros q) → Compress B 12

def FirstSlice : Prop :=
  ∀ (U V : Type) [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [FiniteDimensional F U] [FiniteDimensional F V]
    (q : V → Dual F U) (B : Family F U V), Polar q B → (zeros q).Nonempty →
    ∃ (S : Submodule F U) (H : Submodule F V),
      (cod H:ℝ) + 12*(cod S:ℝ) ≤ 28 * LogLoss (zeros q) ∧ Vanish B S H

end Binary
end Quad
