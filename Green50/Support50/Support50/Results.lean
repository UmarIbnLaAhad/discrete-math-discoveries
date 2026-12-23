module
public import Support50.Density
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Field.ZMod

/-! An exact conditional implication to Green's Problem 50. The geometric
premise on triple sums of supports is not proved here. The reduction
uses nine summands and translates by a tenth. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section

open Finset
namespace Support50

open scoped Pointwise
open MvPolynomial

def supp {n : ℕ} (p : Poly n) : Set (V n) := {x | eval x p ≠ 0}

def SupportProblem : Prop :=
  ∃ K > (0:ℝ), ∀ (n : ℕ) (p : Poly n), (∃ x, eval x p ≠ 0) →
    ∃ (W : Submodule F (V n)) (v : V n),
      v +ᵥ (W : Set (V n)) ⊆ supp p + supp p + supp p ∧
      (n : ℝ) - K * p.totalDegree ≤ Module.finrank F W

/-- This is the Green 50 conclusion, written with log₂ as a quotient
of natural logarithms. Its truth is conditional on SupportProblem. -/
theorem green50_of_support (h : SupportProblem) :
    ∃ C > (0:ℝ), ∀ (n : ℕ) (A : Finset (V n)), A.Nonempty →
      ∃ (W : Submodule F (V n)) (v : V n),
        v +ᵥ (W : Set (V n)) ⊆ ↑((10:ℕ) • A) ∧
        (n : ℝ) - C * (Real.log (1 / (A.dens : ℝ)) / Real.log 2) ≤ Module.finrank F W := by
  obtain ⟨K,hK,step⟩ := h
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hg := Real.log_pos φ_gt_one
  refine ⟨K * (Real.log 2 / Real.log φ), by positivity, ?_⟩
  intro n A ha
  obtain ⟨p,hp,inside,b⟩ := support_low_degree ha
  obtain ⟨W,v,s,dim⟩ := step n p hp
  obtain ⟨a,ha⟩ := ha
  refine ⟨W,a+v,?_,?_⟩
  · rw [Set.vadd_set_subset_iff]
    intro w hw
    have hk := Set.vadd_set_subset_iff.mp s hw
    obtain ⟨x,hx,z,hz,e1⟩ := Set.mem_add.mp hk
    obtain ⟨y,hy,t,ht,e2⟩ := Set.mem_add.mp hx
    have m : v+w ∈ (9:ℕ) • A := by
      rw [show (9:ℕ)=3+3+3 by rfl, add_nsmul,add_nsmul]
      exact Finset.mem_add.mpr ⟨x,Finset.mem_add.mpr ⟨y,inside y hy,t,inside t ht,e2⟩,
        z,inside z hz,e1⟩
    change (a+v)+w ∈ (10 : ℕ) • A
    rw [show (10:ℕ)=1+9 by rfl,add_nsmul,one_nsmul,add_assoc]
    exact Finset.mem_add.mpr ⟨a,ha,v+w,m,rfl⟩
  · refine le_trans ?_ dim
    rw [mul_assoc K]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left b hK.le) _

#print axioms support_low_degree
#print axioms green50_of_support
