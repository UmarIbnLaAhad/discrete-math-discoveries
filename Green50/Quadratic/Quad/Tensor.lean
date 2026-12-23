module

public import Quad.Space
public import Mathlib.FieldTheory.IsAlgClosed.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

open Finset Module
namespace Quad

abbrev T3 (I J : Type) := I → J → J → F

variable {I J : Type} [Fintype I] [Fintype J]
  {K : Type} [Field K] [Algebra F K]

def ev (B : T3 I J) (u : I → K) (x y : J → K) : K :=
  ∑ i, ∑ j, ∑ k, u i * x j * y k * algebraMap F K (B i j k)

def Rect (B : T3 I J) (S : Submodule K (I → K)) (X Y : Submodule K (J → K)) : Prop :=
  ∀ u ∈ S, ∀ x ∈ X, ∀ y ∈ Y, ev B u x y = 0

def RectBound (K : Type) [Field K] [Algebra F K] (B : T3 I J) : Prop :=
  ∃ (S : Submodule K (I → K)) (X Y : Submodule K (J → K)),
    cod X + cod Y < 12 * finrank K S ∧ Rect B S X Y

def BaseBound (B : T3 I J) : Prop :=
  ∃ (S : Submodule F (I → F)) (X : Submodule F (J → F)),
    cod X < 12 * finrank F S ∧ Rect B S X X

def AltArray (B : T3 I J) : Prop :=
  (∀ i j, B i j j = 0) ∧ ∀ i j k, B i j k = B i k j

def UniformBound (K : Type) [Field K] [Algebra F K] (B : T3 I J) : Prop :=
  ∃ (S : Submodule K (I → K)) (H : Submodule K (J → K)),
    cod H < 4 * finrank K S ∧ Rect B S H H

def NoZero (B : T3 I J) : Prop :=
  ∃ q : (J → F) → I → F, (∀ x y i, q (x+y) i + q x i + q y i + q 0 i =
    ∑ j, ∑ k, x j * y k * B i j k) ∧ ∀ x, q x ≠ 0

def ExtensionBound (B : T3 I J) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (_ : IsAlgClosed K) (_ : CharP K 2),
      UniformBound K B

end Quad
