module
public import Dense50.Minimax
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Field.ZMod

/-! Binary block notation for the sharpness examples. -/
set_option autoImplicit false
@[expose] public noncomputable section
open Finset Real
open scoped Classical
namespace Dense50.Lower

abbrev F := ZMod 2
abbrev Cube (I : Type) := I → F
variable {I : Type} [Fintype I] [DecidableEq I]

def wt (x : Cube I) : ℕ := (univ.filter fun i => x i ≠ 0).card
def ball (I : Type) [Fintype I] [DecidableEq I] : Finset (Cube I) :=
  univ.filter fun x => 2 * wt x < Fintype.card I

def maj (x : Cube I) : ℝ := if 2 * wt x < Fintype.card I then 1 else -1
def sg (x : F) : ℝ := if x = 0 then 1 else -1
def wal (s : Finset I) (x : Cube I) : ℝ := ∏ i ∈ s, sg (x i)

def expect {E : Type} [Fintype E] (p : Point E) (f : E → ℝ) : ℝ := ∑ x, p.p x * f x
def coeff (f : Cube I → ℝ) (s : Finset I) : ℝ :=
  expect (uni (Cube I)) (fun x => f x * wal s x)
def fourier (p : Point (Cube I)) (s : Finset I) : ℝ := expect p (wal s)

def tie (n : ℕ) : ℝ :=
  (Nat.choose (n-1) ((n-1)/2) : ℝ) / 2^(n-1)

end Dense50.Lower
