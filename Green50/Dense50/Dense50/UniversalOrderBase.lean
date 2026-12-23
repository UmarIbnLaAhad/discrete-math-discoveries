module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Compactness of the finite simplex with its rank budget, and averages
under a convex combination with a point mass. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section
open Finset
namespace Dense50
namespace UnivOrder

variable {X : Type} [Fintype X]

def av (p f : X → ℝ) : ℝ := ∑ x, p x * f x

lemma cont_av (f : X → ℝ) : Continuous (fun p : X → ℝ => av p f) :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)

def admissible (r : X → ℝ) (R : ℝ) : Set (X → ℝ) :=
  {p | (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧ av p r ≤ R}

lemma compact_admissible (r : X → ℝ) (R : ℝ) :
    IsCompact (admissible r R) := by
  have h₁ := isCompact_Icc (a := (0:X → ℝ)) (b := 1)
  have h₂ : IsClosed {p : X → ℝ | (∑ x, p x) = 1} :=
    isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
  have h₃ : IsClosed {p : X → ℝ | av p r ≤ R} :=
    isClosed_le (cont_av _) continuous_const
  have eq : admissible r R =
      Set.Icc (0:X → ℝ) 1 ∩ {p | (∑ x, p x) = 1} ∩ {p | av p r ≤ R} := by
    ext p
    constructor
    · rintro ⟨hp,hs,hr⟩
      refine ⟨⟨⟨hp,?_⟩,hs⟩,hr⟩
      intro x
      exact (single_le_sum (f := p) (fun i _ => hp i) (mem_univ x)).trans_eq hs
    · rintro ⟨⟨⟨hp,_⟩,hs⟩,hr⟩
      exact ⟨hp,hs,hr⟩
  rw [eq]
  exact (h₁.inter_right h₂).inter_right h₃

def atom (x : X) : X → ℝ := by
  classical
  exact fun y => if x=y then 1 else 0

omit [Fintype X] in
lemma atom_nonneg (x y : X) : 0 ≤ atom x y := by
  unfold atom
  split <;> norm_num

lemma sum_atom (x : X) : ∑ y, atom x y = 1 := by
  classical
  simp [atom]

lemma av_atom (x : X) (f : X → ℝ) : av (atom x) f = f x := by
  classical
  simp [atom,av]

def tilt (p : X → ℝ) (x : X) (t : ℝ) : X → ℝ :=
  fun y => (1-t)*p y+t*atom x y

lemma sum_tilt {p : X → ℝ} (h : ∑ y, p y=1) (x : X) (t : ℝ) :
    ∑ y, tilt p x t y = 1 := by
  simp only [tilt,sum_add_distrib,← mul_sum,h,sum_atom]
  ring

lemma av_tilt (p : X → ℝ) (x : X) (t : ℝ) (f : X → ℝ) :
    av (tilt p x t) f = (1-t)*av p f + t*f x := by
  conv_rhs => rhs; rhs; rw [← av_atom x f]
  simp only [tilt,av,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

lemma tilt_mem {p : X → ℝ} {r : X → ℝ} {R : ℝ}
    (hp : p ∈ admissible r R) {x : X} (hx : r x ≤ R) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) : tilt p x t ∈ admissible r R := by
  refine ⟨fun y => add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hp.1 y))
      (mul_nonneg ht (atom_nonneg _ _)),sum_tilt hp.2.1 x t,?_⟩
  rw [av_tilt]
  linarith only [mul_le_mul_of_nonneg_left hp.2.2 (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hx ht]

end UnivOrder
end Dense50
