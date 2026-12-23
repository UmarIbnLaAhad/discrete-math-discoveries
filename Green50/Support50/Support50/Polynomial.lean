module
public import Support50.Moments
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
/-! High-order moments give polynomials of low complementary degree. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section

open Finset
namespace Support50

open MvPolynomial
variable {n : ℕ}

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) F

def block (S : J n) : Poly n := ∏ i ∈ Sᶜ, (1 + MvPolynomial.X i)
def poly (f : Cube n) : Poly n :=
  ∑ S : J n, C (moment f S) * block S

theorem poly_eval (f : Cube n) (x : V n) : eval x (poly f) = f x := by
  rw [invert f x]
  simp [poly,block,map_sum,map_prod]

lemma block_degree (S : J n) : (block S).totalDegree ≤ n-S.card := by
  unfold block
  refine (totalDegree_finsetProd Sᶜ (fun i => (1 + MvPolynomial.X i : Poly n))).trans ?_
  calc
    _ ≤ ∑ _i ∈ Sᶜ, 1 := by
      refine sum_le_sum fun i _ => (totalDegree_add ..).trans ?_
      simp
    _ = _ := by simp [card_compl]

lemma Lead.degree {f : Cube n} {S : J n} (h : Lead f S) :
    (poly f).totalDegree ≤ n - S.card := by
  unfold poly
  refine totalDegree_finsetSum_le fun T _ => ?_
  by_cases e : moment f T = 0
  · simp [e]
  have hle : S.card ≤ T.card := le_of_not_gt fun k =>
    (h.2 T e).not_gt (wt_card k)
  exact (totalDegree_mul ..).trans (by
    rw [totalDegree_C,zero_add]
    exact (block_degree T).trans (Nat.sub_le_sub_left hle _))

lemma Lead.nonzero {f : Cube n} {S : J n} (h : Lead f S) :
    ∃ x, eval x (poly f) ≠ 0 := by
  by_contra! e
  apply h.1
  apply sum_eq_zero
  intro x _
  rw [← poly_eval f x,e x,zero_mul]
