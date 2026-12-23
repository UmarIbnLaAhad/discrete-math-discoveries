module

public import Quad.SpecBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

namespace Quad.Ext
open MvPolynomial Finset

variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder J]
  [DecidableEq I] [Field K] {k : ℕ}

namespace SpecRoot

section Truncate

variable {R : Type} [CommRing R]

private def truncated (k : ℕ) (w : E J R) : E J R :=
  fun t => if t.card + 2 ≤ k then w t else 0

omit [Fintype J] [LinearOrder J] in
private theorem truncate_small (k : ℕ) (w : E J R) :
    small (k-2) (truncated k w) := by
  intro t ht
  rw [truncated,ite_eq_right (by omega)]

private theorem truncate_step (M : J → J → R) (w : E J R) (k : ℕ) :
    step M (truncated k w) = fun t => if t.card ≤ k then step M w t else 0 := by
  funext t
  simp only [step,E,Finset.sum_apply]
  by_cases hk : t.card ≤ k
  · rw [ite_eq_left hk]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split
    · simp only [Pi.smul_apply,up]
      by_cases hi : i ∈ t
      · rw [ite_eq_left hi,ite_eq_left hi]
        by_cases hj : j ∈ t.erase i
        · rw [ite_eq_left hj,ite_eq_left hj,truncated,ite_eq_left]
          rw [card_erase_of_mem hj,card_erase_of_mem hi]
          have hu := card_pos.mpr (show t.Nonempty from ⟨i,hi⟩)
          have hv := card_pos.mpr (show (t.erase i).Nonempty from ⟨j,hj⟩)
          rw [card_erase_of_mem hi] at hv
          omega
        · rw [ite_eq_right hj,ite_eq_right hj]
      · rw [ite_eq_right hi,ite_eq_right hi]
    · rfl
  · rw [ite_eq_right hk]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    split
    · rw [Pi.smul_apply]
      by_cases hi : i ∈ t
      · rw [up,ite_eq_left hi,up]
        by_cases hj : j ∈ t.erase i
        · rw [ite_eq_left hj,truncated,ite_eq_right,smul_zero]
          rw [card_erase_of_mem hj,card_erase_of_mem hi]
          omega
        · rw [ite_eq_right hj,smul_zero]
      · rw [up,ite_eq_right hi,smul_zero]
    · rfl

theorem low_witness (M : J → J → R) (w : E J R)
    (hw : small k (step M w)) (hne : step M w ≠ 0) :
    ∃ l : ℕ, l+2 ≤ k ∧ ∃ v : E J R, small l v ∧ step M v = step M w := by
  have eq : step M (truncated k w) = step M w := by
    rw [truncate_step]
    funext t
    split
    · rfl
    · rename_i h
      exact (hw t (lt_of_not_ge h)).symm
  have h : 2 ≤ k := by
    by_contra h
    have hz : truncated k w = 0 := by
      funext t
      rw [truncated,ite_eq_right (by omega)]
      rfl
    rw [hz,step_zero] at eq
    exact hne eq.symm
  exact ⟨k-2,by omega,truncated k w,truncate_small k w,eq⟩

end Truncate
end SpecRoot
end Quad.Ext

#print axioms Quad.Ext.SpecRoot.low_witness

