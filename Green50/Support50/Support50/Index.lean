module
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
/-! A graded additive order on square-free indices. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section

open Finset
namespace Support50

abbrev F := ZMod 2
abbrev J (n : ℕ) := Finset (Fin n)
abbrev V (n : ℕ) := Fin n → F
abbrev Cube (n : ℕ) := V n → F
abbrev Family (n : ℕ) := Finset (J n)

private lemma binary_bound (m : ℕ) : ∑ i ∈ range m, (2:ℕ)^i < 2^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,pow_succ]
    omega

private lemma strict_binary {s t : Finset ℕ} {i : ℕ}
    (a : i ∈ t \ s) (b : ∀ j ∈ s \ t, j ≤ i) :
    ∑ j ∈ s, (2:ℕ)^j < ∑ j ∈ t, (2:ℕ)^j := by
  rw [← sum_sdiff_lt_sum_sdiff]
  have sb : s \ t ⊆ range i := by
    intro j hj
    refine mem_range.mpr (lt_of_le_of_ne (b j hj) ?_)
    intro h
    subst j
    exact (mem_sdiff.mp a).2 (mem_sdiff.mp hj).1
  exact lt_of_le_of_lt (sum_le_sum_of_subset sb)
    ((binary_bound i).trans_le (single_le_sum (fun _ _ => Nat.zero_le _) a))

private lemma binary_inj {s t : Finset ℕ} (e : ∑ j ∈ s, (2:ℕ)^j = ∑ j ∈ t, (2:ℕ)^j) :
    s=t := by
  let r := (s \ t) ∪ (t \ s)
  by_cases h : r.Nonempty
  · have a := mem_union.mp (r.max'_mem h)
    have b := fun i hi => r.le_max' i hi
    rcases a with a|a
    · exact (strict_binary a (fun _ hi => b _ (mem_union.mpr (.inr hi)))).ne e.symm |>.elim
    · exact (strict_binary a (fun _ hi => b _ (mem_union.mpr (.inl hi)))).ne e |>.elim
  · ext i
    constructor
    · intro hi
      by_contra hn
      exact h ⟨i,mem_union.mpr (.inl (mem_sdiff.mpr ⟨hi,hn⟩))⟩
    · intro hi
      by_contra hn
      exact h ⟨i,mem_union.mpr (.inr (mem_sdiff.mpr ⟨hi,hn⟩))⟩

variable {n : ℕ}

def bits (s : J n) : ℕ := ∑ i ∈ s, 2^i.val
def wt (s : J n) : ℕ := s.card * (bits (univ : J n) + 1) + bits s

lemma bits_inj {s t : J n} (e : bits s = bits t) : s=t := by
  apply map_injective Fin.valEmbedding
  apply binary_inj
  rw [sum_map,sum_map]
  exact e

lemma wt_card {s t : J n} (h : s.card < t.card) : wt s < wt t := by
  have a : bits s ≤ bits (univ : J n) := sum_le_sum_of_subset (subset_univ s)
  have b := Nat.mul_le_mul_right (bits (univ : J n)+1) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at b
  unfold wt
  omega

lemma wt_inj {s t : J n} (e : wt s = wt t) : s=t := by
  have h : s.card = t.card := le_antisymm
    (le_of_not_gt fun h => (wt_card h).ne e.symm)
    (le_of_not_gt fun h => (wt_card h).ne e)
  unfold wt at e
  rw [h] at e
  exact bits_inj (Nat.add_left_cancel e)

lemma wt_union {s t : J n} (h : Disjoint s t) : wt (s ∪ t) = wt s + wt t := by
  unfold wt bits
  rw [card_union_of_disjoint h,sum_union h,add_mul]
  omega

lemma wt_insert {i : Fin n} {s : J n} (h : i ∉ s) :
    wt (insert i s) = wt s + wt ({i} : J n) := by
  rw [← wt_union (by simp [h] : Disjoint s ({i} : J n))]
  simp
