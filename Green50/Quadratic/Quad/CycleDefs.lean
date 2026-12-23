module

public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
namespace Quad
open Finset

abbrev F := ZMod 2
abbrev Vec (r : ℕ) := Fin r → F

theorem twice (x : F) : x + x = 0 := by
  rw [← two_mul, show (2 : F) = 0 by decide, zero_mul]

theorem square (x : F) : x*x = x := by
  have h : ∀ y : F, y*y = y := by decide
  exact h x

namespace Cycle
variable {r t : ℕ}

abbrev Blocks (r n : ℕ) := {s : Finset (Fin r) // s.card = n}
abbrev Pos (t : ℕ) := ZMod (2*t+1)
abbrev Labels (r t : ℕ) :=
  (J : Blocks r (2*t+1)) → Pos t ≃ ↥J.val
abbrev Domain (r t : ℕ) := Blocks r (2*t+1) → Pos t → F

def label (lab : Labels r t) (J : Blocks r (2*t+1)) (i : Pos t) : Fin r :=
  (lab J i).val

def edges (lab : Labels r t) (J : Blocks r (2*t+1)) (i : Pos t) : Finset (Fin r) :=
  (range t).image fun a => label lab J (i + (↑(2*a+1 : ℕ) : Pos t))

def mono (x : Vec r) (S : Finset (Fin r)) : F := ∏ j ∈ S, x j

def dot (x y : Vec r) : F := ∑ j, x j * y j

def Q (lab : Labels r t) (z : Domain r t) : Vec r :=
  ∑ J, ∑ i, Pi.single (label lab J i) (z J i * z J (i+1))

def testVec (lab : Labels r t) (a : Blocks r (2*t+1) → F) (x : Vec r) : Domain r t :=
  fun J i => a J * mono x (edges lab J i)

def graph (lab : Labels r t) : Set (Domain r t × Vec r) :=
  {p | p.2 = Q lab p.1}

def doubleGraph (lab : Labels r t) : Set (Domain r t × Vec r) :=
  {p | ∃ z w : Domain r t, p = (z + w, Q lab z + Q lab w)}

end Cycle
end Quad
