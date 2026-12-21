import Subsets.Invariant

namespace Subsets
open Finset

def Middle (m j : ℕ) := width m ≤ 3*j ∧ 3*j ≤ 2*width m
def room (m j : ℕ) := min (3*j-width m) (2*width m-3*j) + 1

variable {m j r t W b : ℕ}

lemma room_pos (m j : ℕ) : 1 ≤ room m j := by unfold room;omega
lemma room_upper (m j : ℕ) : room m j ≤ width m+1 := by unfold room;omega

lemma step_bound (hm : 36 ≤ m) :
    10*a (m+1) ≤ width m ∧ width m ≤ width (m+1) := by
  have e := (invariant (m+1) (by omega)).sum
  rw [width_succ] at *
  omega

lemma two_or_room (hm : 36 ≤ m) (c : Middle (m+1) j) :
    (∃ x y, Middle m x ∧ Middle m y ∧ row (m+1) j = row m x + row m y) ∨
    (∃ x, Middle m x ∧ row m x ≤ row (m+1) j ∧ 2 * room (m+1) j ^ 2 ≤ room m x ^ 2) := by
  have h := (step_bound hm).1
  have share {x y : ℕ} (e : 3*x ≤ 2*y) : 2*x^2 ≤ y^2 := by
    have t := Nat.pow_le_pow_left e 2
    rw [mul_pow,mul_pow] at t
    omega
  unfold Middle at *
  rw [width_succ] at c
  by_cases low : 3*j < width m + 3*a (m+1)
  · right
    refine ⟨j,⟨by omega,by omega⟩,row_mono (by omega),share ?_⟩
    unfold room
    rw [width_succ]
    omega
  have fit : a (m+1) ≤ j := by omega
  rw [row_succ,addWeight,shift,ite_eq_left fit]
  by_cases high : 2*width m < 3*j
  · right
    refine ⟨j-a (m+1),⟨by omega,by omega⟩,Nat.le_add_left _ _,share ?_⟩
    unfold room
    rw [width_succ]
    omega
  exact Or.inl ⟨j,j-a (m+1),⟨by omega,by omega⟩,⟨by omega,by omega⟩,rfl⟩

def LowerAt (r W t : ℕ) := ∀ m j, r ≤ m → width m+1 ≤ W → Middle m j → t ≤ row m j

lemma double_step (hr : 36 ≤ r) (base : LowerAt r W t) (b : ℕ)
    (hm : r+b ≤ m) (hw : width m+1 ≤ W) (c : Middle m j)
    (force : W^2 < 2^b * room m j^2) : 2*t ≤ row m j := by
  induction b generalizing m j with
  | zero =>
    have a := Nat.pow_le_pow_left ((room_upper m j).trans hw) 2
    simp only [pow_zero,one_mul] at force
    omega
  | succ b ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hm' : 36 ≤ m := by omega
      have w := (step_bound hm').2
      rcases two_or_room hm' c with ⟨x,y,cx,cy,e⟩|⟨x,cx,le,mul⟩
      · have := base m x (by omega) (by omega) cx
        have := base m y (by omega) (by omega) cy
        omega
      · apply le_trans _ le
        apply ih (by omega) (by omega) cx
        rw [pow_succ 2 b,Nat.mul_assoc] at force
        exact lt_of_lt_of_le force (Nat.mul_le_mul_left _ mul)

lemma many (h : W^2 < 2^b) (k : ℕ) : LowerAt (36+b*k) W (2^k) := by
  induction k with
  | zero =>
    intro m j hm hw hj
    have inv := invariant m (by omega)
    have := inv.sum
    have := inv.big
    have cube := inv.cube j
    have pd : 0 < depth (width m) j := by unfold Middle at hj;unfold depth;omega
    have p := Nat.pow_pos (n := 3) pd
    rw [pow_zero]
    omega
  | succ k ih =>
    intro m j hm hw hj
    rw [Nat.mul_succ,←Nat.add_assoc] at hm
    rw [pow_succ,Nat.mul_comm]
    apply double_step (by omega) ih _ hm hw hj
    exact lt_of_lt_of_le h (Nat.le_mul_of_pos_right _ (Nat.pow_pos (room_pos m j)))

lemma many_log (q m j k : ℕ) (hm : 36+(10*q+1)*k ≤ m)
    (hw : width m + 1 ≤ 2^(5*q)) (c : Middle m j) : 2^k ≤ row m j := by
  have h : (2^(5*q))^2 < (2:ℕ)^(10*q+1) := by
    rw [←pow_mul,show 5*q*2=10*q by omega,pow_succ]
    have : 0 < 2^(10*q) := Nat.pow_pos (by decide)
    omega
  exact many h k m j hm hw c

end Subsets
