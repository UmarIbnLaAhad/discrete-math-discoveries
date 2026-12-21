import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

namespace Subsets
open Finset

/-- The first m indices are 1,...,m, represented by i+1 for i in range m. -/
def choices (f : ℕ → ℕ) (m n : ℕ) : ℕ :=
  ((range m).powerset.filter fun S => ∑ i ∈ S, f (i+1) = n).card

def Rule (f : ℕ → ℕ) : Prop :=
  f 1 = 1 ∧ f 2 = 2 ∧ f 3 = 3 ∧ ∀ n, 4 ≤ n → f n = choices f (n-1) n

/-- Multiplication of the coefficient array by 1+x^w. -/
def shift (v : ℕ → ℕ) (w j : ℕ) := if w ≤ j then v (j-w) else 0
def addWeight (v : ℕ → ℕ) (w j : ℕ) := v j + shift v w j

def row : ℕ → ℕ → ℕ
  | 0 => fun j => if j = 0 then 1 else 0
  | m+1 => addWeight (row m) (if m+1 ≤ 3 then m+1 else row m (m+1))

def a (n : ℕ) := if n ≤ 3 then n else row (n-1) n
def width (m : ℕ) := ∑ i ∈ range m, a (i+1)

theorem row_succ (m : ℕ) : row (m+1) = addWeight (row m) (a (m+1)) := by
  rw [row,a,Nat.add_sub_cancel]

lemma width_succ (m : ℕ) : width (m+1) = width m + a (m+1) := sum_range_succ _ m

lemma late (n : ℕ) (hn : 4 ≤ n) : a n = row (n-1) n := by
  rw [a,ite_eq_right (by omega)]

theorem row_eq (m j : ℕ) : row m j = choices a m j := by
  have e (m j : ℕ) : choices a m j =
      ∑ S ∈ (range m).powerset, if ∑ i ∈ S, a (i+1) = j then 1 else (0:ℕ) := by
    simp [choices]
  induction m generalizing j with
  | zero =>
    rw [e]
    by_cases h : j=0 <;> simp only [row,range_zero,powerset_empty,sum_singleton,sum_empty,eq_comm, h,ite_true,ite_false]
  | succ m ih =>
    rw [row_succ, addWeight, ih, e, e, range_add_one, sum_powerset_insert (by simp)]
    congr 1
    unfold shift
    split
    · rename_i le
      rw [ih,e]
      refine sum_congr rfl fun S hs => ?_
      rw [sum_insert (notMem_mono (mem_powerset.mp hs) (by simp))]
      split <;> split <;> omega
    · rename_i lt
      symm
      apply sum_eq_zero
      intro S hs
      rw [sum_insert (notMem_mono (mem_powerset.mp hs) (by simp)),ite_eq_right (by omega)]

theorem a_rule : Rule a := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro n hn
  rw [late n hn,row_eq]

lemma rule_eq {f : ℕ → ℕ} (h : Rule f) (n : ℕ) (hn : 1 ≤ n) : f n = a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases le : n ≤ 3
    · obtain ⟨h1,h2,h3,_⟩ := h
      rw [a,ite_eq_left le]
      rcases (show n=1 ∨ n=2 ∨ n=3 by omega) with rfl|rfl|rfl <;> assumption
    rw [h.2.2.2 n (by omega),a_rule.2.2.2 n (by omega)]
    unfold choices
    congr 1
    ext S
    rw [mem_filter,mem_filter]
    refine and_congr_right fun hS => ?_
    have eq : ∑ i ∈ S, f (i+1) = ∑ i ∈ S, a (i+1) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp (mem_powerset.mp hS hi)
      exact ih _ (by omega) (by omega)
    rw [eq]

lemma row_support {m j : ℕ} (h : width m < j) : row m j = 0 := by
  rw [row_eq,choices,card_eq_zero,filter_eq_empty_iff]
  intro S hs eq
  have le := sum_le_sum_of_subset (f := fun i => a (i+1)) (mem_powerset.mp hs)
  unfold width at h
  omega

lemma row_mono {j m r : ℕ} (h : m ≤ r) : row m j ≤ row r j := by
  induction r,h using Nat.le_induction with
  | base => exact le_rfl
  | succ r _ ih =>
    rw [row_succ,addWeight]
    omega

lemma row_count (m j : ℕ) : row m j ≤ 2^m := by
  rw [row_eq,choices]
  simpa only [card_powerset,card_range] using
    (card_filter_le (range m).powerset (fun S => ∑ i ∈ S, a (i+1) = j))

/-- Difference of adjacent coefficients after multiplication by 12x - 11. -/
def gap (v : ℕ → ℕ) (j : ℕ) : ℤ :=
  12*(shift v 1 j : ℤ) - 11*(v j : ℤ)

def depth (s j : ℕ) := min j (s-j)

def Cube (v : ℕ → ℕ) (s : ℕ) : Prop :=
  ∀ j, depth s j ^ 3 ≤ 300 * v j

def Edge (v : ℕ → ℕ) (s m : ℕ) : Prop :=
  ∀ j, -40 ≤ gap v j ∧ (35 ≤ j → 0 ≤ gap v j) ∧
    (100 ≤ depth (s+1) j → 20*(depth (s+1) j:ℤ) ≤ gap v j + 40*m)

structure Inv (m : ℕ) : Prop where
  sum : 11 * a m ≤ width m
  big : 3 * m ≤ a m
  cube : Cube (row m) (width m)
  edge : Edge (row m) (width m) m

end Subsets
