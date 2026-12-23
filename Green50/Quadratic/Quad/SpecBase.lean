module
public import Quad.ExtBasic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.MvPolynomial.Rename

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

namespace Quad.Ext
open MvPolynomial

variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder J]
  [DecidableEq I] [Field K]

def putAt (i : I) (a : K) : MvPolynomial I K →+* MvPolynomial I K :=
  (aeval (R:=K) (fun j => if j = i then C a else X j)).toRingHom

def genAt (K : Type) [Field K] (i : I) :
    MvPolynomial I K →+* MvPolynomial I (RatFunc K) :=
  eval₂Hom (C.comp (algebraMap K (RatFunc K)))
    (fun j => if j = i then C (RatFunc.X : RatFunc K) else X j)

def univAt (i : I) : Polynomial K →+* MvPolynomial I K :=
  (Polynomial.aeval (X i : MvPolynomial I K)).toRingHom

def cycle (k : ℕ) (M : J → J → MvPolynomial I K) (z : E J (MvPolynomial I K)) : Prop :=
  small k z ∧ step M z = 0 ∧ ¬ ∃ w, step M w = z

def killed (i : I) (M : J → J → MvPolynomial I K) (z : E J (MvPolynomial I K)) : Prop :=
  ∃ p : Polynomial K, p ≠ 0 ∧ ∃ w, step M w = univAt i p • z

end Quad.Ext
