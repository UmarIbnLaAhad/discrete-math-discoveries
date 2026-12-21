import Ding.Word
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Ding

/-- Weight on the half-open interval [i,i+n). -/
def win (w : Letter → ℤ) (i n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, w (st (i+j))

@[simp] theorem win_zero (w : Letter → ℤ) (i : ℕ) : win w i 0 = 0 := by
  simp [win]

theorem win_succ (w : Letter → ℤ) (i n : ℕ) :
    win w i (n+1) = win w i n + w (st (i+n)) := by
  simp [win, Finset.sum_range_succ]

theorem win_add (w : Letter → ℤ) (i n m : ℕ) :
    win w i (n+m) = win w i n + win w (i+n) m := by
  simp [win, Finset.sum_range_add, Nat.add_assoc]

theorem win_bound {w : Letter → ℤ} {B : ℤ} (h : ∀ a, -B ≤ w a ∧ w a ≤ B) (i n : ℕ) :
    -(n:ℤ)*B ≤ win w i n ∧ win w i n ≤ (n:ℤ)*B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [win_succ]
    push_cast
    obtain ⟨L,U⟩ := h (st (i+n))
    constructor <;> linarith [ih.1, ih.2]

theorem win_four (w : Letter → ℤ) (i n : ℕ) :
    win w (4*i) (4*n) = win (four w) i n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, win_add, ih, win_succ (four w), ← Nat.mul_add]
    congr 1
    generalize i+n = k
    rw [win_succ, win_succ, win_succ, win_succ, win_zero, zero_add, Nat.add_zero,
      show 4*k+3 = 2*(2*k+1)+1 by omega, show 4*k+2 = 2*(2*k+1) by omega,
      show 4*k = 2*(2*k) by omega]
    simp only [st_even, st_odd, four]

/-- Boundary data needed even when the right margin crosses a whole group of four. -/
def frame (i n : ℕ) : Letter × Letter × Letter :=
  (st i, st (i+n), st (i+n+1))

theorem same_four {i j : ℕ} (h : st i = st j) (t : ℕ) (ht : t < 4) :
    st (4*i+t) = st (4*j+t) := by
  have split4 (a : ℕ) : st (4*a+t) =
      if t = 0 then left (left (st a)) else
      if t = 1 then right (left (st a)) else
      if t = 2 then left (right (st a)) else right (right (st a)) := by
    interval_cases t
    · rw [Nat.add_zero, show 4*a = 2*(2*a) by omega, st_even, st_even]; rfl
    · rw [show 4*a = 2*(2*a) by omega, st_odd, st_even]; rfl
    · rw [show 4*a+2 = 2*(2*a+1) by omega, st_even, st_odd]; rfl
    · rw [show 4*a+3 = 2*(2*a+1)+1 by omega, st_odd, st_odd]; rfl
  rw [split4 i, split4 j, h]

theorem same_eight {i j : ℕ} (h : st i = st j) (h1 : st (i+1) = st (j+1))
    (t : ℕ) (ht : t < 8) : st (4*i+t) = st (4*j+t) := by
  by_cases small : t < 4
  · exact same_four h t small
  rw [show 4*i+t = 4*(i+1)+(t-4) by omega, show 4*j+t = 4*(j+1)+(t-4) by omega]
  exact same_four h1 _ (by omega)

theorem frame_step {i j n m s r : ℕ} (h : frame i n = frame j m)
    (hs : s < 4) (hr : r < 4) : frame (4*i+s) (4*n+r) = frame (4*j+s) (4*m+r) := by
  simp only [frame, Prod.mk.injEq] at h ⊢
  rw [show 4*i+s+(4*n+r) = 4*(i+n)+(s+r) by omega,
      show 4*j+s+(4*m+r) = 4*(j+m)+(s+r) by omega, Nat.add_assoc _ (s+r) 1,
      Nat.add_assoc _ (s+r) 1]
  exact ⟨same_four h.1 _ hs, same_eight h.2.1 h.2.2 _ (by omega),
    same_eight h.2.1 h.2.2 _ (by omega)⟩

def edge (w : Letter → ℤ) (i n s r : ℕ) : ℤ :=
  win w (4*(i+n)) (s+r) - win w (4*i) s

theorem win_step (w : Letter → ℤ) (i n s r : ℕ) :
    win w (4*i+s) (4*n+r) = win (four w) i n + edge w i n s r := by
  have h := win_add w (4*i) s (4*n+r)
  rw [show s+(4*n+r) = 4*n+(s+r) by omega, win_add, win_four, ← Nat.mul_add] at h
  unfold edge
  omega

theorem edge_eq (w : Letter → ℤ) {i j n m s r : ℕ} (h : frame i n = frame j m)
    (hs : s < 4) (hr : r < 4) : edge w i n s r = edge w j m s r := by
  simp only [frame, Prod.mk.injEq] at h
  unfold edge win
  congr 1
  · refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [same_eight h.2.1 h.2.2 k (by have := Finset.mem_range.mp hk; omega)]
  · refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [same_four h.1 k (by have := Finset.mem_range.mp hk; omega)]

theorem edge_bound {w : Letter → ℤ} {B : ℤ} (hw : ∀ a, -B ≤ w a ∧ w a ≤ B)
    (hB : 0 ≤ B) (i n : ℕ) {s r : ℕ} (hs : s < 4) (hr : r < 4) :
    -(9*B) ≤ edge w i n s r ∧ edge w i n s r ≤ 9*B := by
  unfold edge
  have h₁ := win_bound hw (4*(i+n)) (s+r)
  have h₂ := win_bound hw (4*i) s
  have h₃ := mul_le_mul_of_nonneg_right (show ((s+r : ℕ) : ℤ) + (s:ℤ) ≤ 9 by omega) hB
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

namespace Scale
variable (p : Scale)
abbrev Z := win p.z
abbrev X := win p.x
abbrev Y := win p.y

theorem step_z (i n s r : ℕ) :
    p.Z (4*i+s) (4*n+r) = p.X i n + edge p.z i n s r := by
  rw [Z, win_step, funext p.zx]

theorem step_x (i n s r : ℕ) :
    p.X (4*i+s) (4*n+r) = p.Y i n + edge p.x i n s r := by
  rw [X, win_step, funext p.xy]

theorem step_y (i n s r : ℕ) :
    p.Y (4*i+s) (4*n+r) = 2*p.X i n + 2*p.Y i n + edge p.y i n s r := by
  rw [Y, win_step]
  simp only [X, win, p.yxy, Finset.sum_add_distrib, ← Finset.mul_sum]

end Scale
end Ding
