import Subsets.Start

namespace Subsets
open Finset

variable {s w m n j : ℕ} {v : ℕ → ℕ}

lemma cube_share (x y d : ℕ) (h : 18*d ≤ 11*(x+y)) : d^3 ≤ x^3+y^3 := by
  have a : (x+y)^3 ≤ 4*(x^3+y^3) := by
    have c : ((x:ℤ)+y)^3 ≤ 4*((x:ℤ)^3+y^3) := by
      have b := mul_nonneg (sq_nonneg ((x:ℤ)-y)) (show 0 ≤ (x:ℤ)+y by positivity)
      linarith only [b]
    exact_mod_cast c
  have u := Nat.pow_le_pow_left h 3
  rw [mul_pow,mul_pow] at u
  omega

lemma Cube.step (h : Cube v s) (small : 10*w ≤ s) :
    Cube (addWeight v w) (s+w) := by
  intro j
  rw [addWeight]
  by_cases left : 2*j ≤ s
  · rw [show depth (s+w) j = depth s j by unfold depth;omega]
    have := h j
    omega
  have jw : w ≤ j := by omega
  rw [shift,ite_eq_left jw]
  by_cases right : s+2*w ≤ 2*j
  · rw [show depth (s+w) j = depth s (j-w) by unfold depth;omega]
    have := h (j-w)
    omega
  have share : 18*depth (s+w) j ≤ 11*(depth s j + depth s (j-w)) := by
    unfold depth
    omega
  have le := cube_share _ _ _ share
  have := h j
  have := h (j-w)
  omega

lemma gap_step (v : ℕ → ℕ) (w j : ℕ) :
    gap (addWeight v w) j = gap v j + if w ≤ j then gap v (j-w) else 0 := by
  unfold gap shift addWeight
  unfold shift
  rw [show j-1-w = j-w-1 by omega]
  split_ifs <;> omega

lemma Edge.step (h : Edge v s m) (hm : 36 ≤ m)
    (big : 3*(m+1) ≤ w) (small : 10*w ≤ s) : Edge (addWeight v w) (s+w) (m+1) := by
  intro j
  rw [gap_step]
  have base := h j
  by_cases hit : w ≤ j
  · rw [ite_eq_left hit]
    have shifted := h (j-w)
    have pos : 0 ≤ gap v j + gap v (j-w) := by
      by_cases t : 35 ≤ j-w
      · exact add_nonneg (base.2.1 (by omega)) (shifted.2.1 t)
      have deep : depth (s+1) j = j := by unfold depth;omega
      have l := base.2.2 (by omega)
      omega
    refine ⟨by omega,fun _ => pos,?_⟩
    intro deep
    by_cases left : 2*j ≤ s+1
    · have e : depth (s+w+1) j = depth (s+1) j := by unfold depth;omega
      have := base.2.2 (by omega)
      omega
    by_cases right : s+1+2*w ≤ 2*j
    · have e : depth (s+w+1) j = depth (s+1) (j-w) := by unfold depth;omega
      have := shifted.2.2 (by omega)
      have := base.2.1 (by omega)
      omega
    have a := base.2.2 (by unfold depth;omega)
    have b := shifted.2.2 (by unfold depth;omega)
    have e : depth (s+w+1) j + 2*m ≤ depth (s+1) j + depth (s+1) (j-w) := by
      unfold depth
      omega
    omega
  · rw [ite_eq_right hit,add_zero]
    have same : depth (s+w+1) j = depth (s+1) j := by unfold depth;omega
    exact ⟨base.1,base.2.1, fun h => by have := base.2.2 (by omega);omega⟩

lemma cube_large (n : ℕ) (h : 36 ≤ n) : 300*(3*n) ≤ n^3 := by
  have b := Nat.mul_le_mul h h
  have t := Nat.mul_le_mul_right n b
  nlinarith only [t,Nat.zero_le n]

lemma Inv.next_bounds (h : Inv m) (hm : 36 ≤ m) :
    (m+1)^3 ≤ 300*a (m+1) ∧ 3*(m+1) ≤ a (m+1) ∧ 11*a (m+1) ≤ 12*a m := by
  have wd := h.sum
  have am := h.big
  have top : row m m = a m := by
    have same := row_succ (m-1)
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at same
    rw [same,addWeight,shift,ite_eq_right (by omega),add_zero]
    exact (late _ (by omega)).symm
  have next : a (m+1) = row m (m+1) := by rw [late _ (by omega),Nat.add_sub_cancel]
  have cube := h.cube (m+1)
  rw [show depth (width m) (m+1) = m+1 by unfold depth;omega,←next] at cube
  have g := (h.edge (m+1)).2.1 (by omega)
  rw [gap,shift,ite_eq_left (by omega),Nat.add_sub_cancel,top,←next] at g
  have := cube_large (m+1) (by omega)
  omega

lemma Inv.step (h : Inv m) (hm : 36 ≤ m) : Inv (m+1) := by
  obtain ⟨_,large,ratio⟩ := h.next_bounds hm
  have sum := h.sum
  have small : 10*a (m+1) ≤ width m := by omega
  constructor
  · rw [width_succ];omega
  · exact large
  · rw [width_succ,row_succ]
    exact h.cube.step small
  · rw [width_succ,row_succ]
    exact h.edge.step hm large small

theorem invariant (m : ℕ) (hm : 36 ≤ m) : Inv m := by
  induction m,hm using Nat.le_induction with
  | base => exact base_inv
  | succ m hm ih => exact ih.step hm

theorem above (n : ℕ) (hn : 8 ≤ n) : n < a n := by
  by_cases low : n ≤ 36
  · exact Start.initial_gt n hn low
  have := (invariant n (by omega)).big
  omega

theorem cube_growth (n : ℕ) (hn : 37 ≤ n) : n^3 ≤ 300*a n := by
  have h := ((invariant (n-1) (by omega)).next_bounds (by omega)).1
  rwa [Nat.sub_add_cancel (by omega)] at h

theorem ratio (n : ℕ) (hn : 36 ≤ n) : 11*a (n+1) ≤ 12*a n :=
  ((invariant _ hn).next_bounds hn).2.2

end Subsets
