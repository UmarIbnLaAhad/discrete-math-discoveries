module
public import Quad.Tensor
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

open Finset Module
namespace Quad.Ext
abbrev E (J R : Type) := Finset J → R
variable {I J R : Type} [Fintype I] [Fintype J] [LinearOrder J] [CommRing R]

def up (i : J) (z : E J R) : E J R :=
  fun S => if i ∈ S then z (S.erase i) else 0

def down (i : J) (z : E J R) : E J R :=
  fun S => if i ∈ S then 0 else z (insert i S)

def step (M : J → J → R) (z : E J R) : E J R :=
  ∑ i, ∑ j, if i < j then M i j • up i (up j z) else 0

def small (k : ℕ) (z : E J R) : Prop :=
  ∀ S, k < S.card → z S = 0

def bad (k : ℕ) (M : J → J → R) : Prop :=
  ∃ z : E J R, small k z ∧ step M z = 0 ∧ ¬ ∃ w : E J R, step M w = z

variable [Algebra F R]
def matrix (B : T3 I J) (a : I → R) : J → J → R :=
  fun i j => ∑ l, a l * algebraMap F R (B l i j)

def rankMat {K : Type} [Field K] (M : J → J → K) : ℕ :=
  finrank K (LinearMap.range (Matrix.toLin' (Matrix.of M)))

def along {K : Type} [Field K] (M : J → J → K) : Submodule K (J → K) :=
  LinearMap.ker (Matrix.toLin' (Matrix.of M))

def universal (B : T3 I J) : J → J → MvPolynomial I F :=
  matrix B MvPolynomial.X
end Quad.Ext
