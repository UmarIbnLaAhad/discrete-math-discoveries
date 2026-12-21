import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
The word in Yubo Ding, arXiv:2612.29266v1, end of §4.
Index zero has its own state, as the rule only applies for n ≥ 1.
-/
namespace Ding

def Rule (u : ℕ → ℕ) : Prop :=
  u 0 = 0 ∧ u 1 = 1 ∧ u 2 = 0 ∧ u 3 = 0 ∧
  ∀ n : ℕ, 1 ≤ n →
    u (4*n) = u n ∧ u (4*n+1) = u n ∧
    u (4*n+2) = 1 - u (2*n) ∧ u (4*n+3) = u (2*n + u n)

abbrev Letter := Fin 9

def left (a : Letter) : Letter :=
  match a.val with
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 7 | 6 => 6 | 7 => 7 | _ => 6

def right (a : Letter) : Letter :=
  match a.val with
  | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 8 | 6 => 4 | 7 => 3 | _ => 7

def bit (a : Letter) : ℕ :=
  match a.val with
  | 1 | 4 | 6 | 8 => 1
  | _ => 0

def st : ℕ → Letter
  | 0 => 0
  | n+1 => if (n+1)%2 = 0 then left (st ((n+1)/2)) else right (st ((n+1)/2))
termination_by n => n
decreasing_by all_goals omega

def nu (n : ℕ) : ℕ := bit (st n)

theorem st_even (n : ℕ) : st (2*n) = left (st n) := by
  cases n with
  | zero => rw [Nat.mul_zero, st]; rfl
  | succ k =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, st]
    rw [ite_eq_left (by omega), show (2*k+1+1)/2 = k+1 by omega]

theorem st_odd (n : ℕ) : st (2*n+1) = right (st n) := by
  rw [st, ite_eq_right (by omega), show (2*n+1)/2 = n by omega]

theorem st_pos (n : ℕ) (hn : 1 ≤ n) : st n ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · omega
    rw [st]
    split
    · apply (show ∀ a : Letter, a ≠ 0 → left a ≠ 0 by decide)
      exact ih _ (by omega) (by omega)
    · exact (show ∀ a : Letter, right a ≠ 0 by decide) _

theorem nu_binary (n : ℕ) : nu n ≤ 1 :=
  (show ∀ a : Letter, bit a ≤ 1 by decide) (st n)

theorem nu_rule : Rule nu := by
  refine ⟨by rw [nu, st]; rfl, ?_, ?_, ?_, ?_⟩
  · unfold nu
    rw [show 1 = 2*0+1 by rfl, st_odd, st]
    rfl
  · unfold nu
    rw [show 2 = 2*(2*0+1) by rfl, st_even, st_odd, st]
    rfl
  · unfold nu
    rw [show 3 = 2*(2*0+1)+1 by rfl, st_odd, st_odd, st]
    rfl
  intro n hn
  have t : ∀ a : Letter, a ≠ 0 →
      bit (left (left a)) = bit a ∧ bit (right (left a)) = bit a ∧
      bit (left (right a)) = 1 - bit (left a) ∧
      bit (right (right a)) = if bit a = 0 then bit (left a) else bit (right a) := by decide
  have idx : nu (2*n+nu n) = if nu n = 0 then nu (2*n) else nu (2*n+1) := by
    split
    · rename_i h; rw [h, Nat.add_zero]
    · rw [show nu n = 1 by have := nu_binary n; omega]
  rw [idx]
  unfold nu
  rw [show 4*n+3 = 2*(2*n+1)+1 by omega, show 4*n+2 = 2*(2*n+1) by omega,
      show 4*n = 2*(2*n) by omega, st_odd, st_even, st_odd, st_even, st_odd, st_even, st_odd]
  exact t (st n) (st_pos n hn)

theorem rule_unique {u : ℕ → ℕ} (hu : Rule u) : u = nu := by
  obtain ⟨u0,u1,u2,u3,hu⟩ := hu
  obtain ⟨v0,v1,v2,v3,hv⟩ := nu_rule
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> omega
    let m := n/4
    have hm : 1 ≤ m := by dsimp [m]; omega
    have E : n = 4*m ∨ n = 4*m+1 ∨ n = 4*m+2 ∨ n = 4*m+3 := by dsimp [m]; omega
    obtain ⟨ua,ub,uc,ud⟩ := hu m hm
    obtain ⟨va,vb,vc,vd⟩ := hv m hm
    have w := nu_binary m
    have h1 := ih m (by dsimp [m]; omega)
    have h2 := ih (2*m) (by dsimp [m]; omega)
    have hn4 : 4*m ≤ n := by dsimp [m]; omega
    have h3 := ih (2*m + nu m) (by omega)
    rw [h1] at ud
    rcases E with e|e|e|e <;> rw [e] <;> omega

/-- The complete substitution of one letter at base four. -/
def four (w : Letter → ℤ) (a : Letter) : ℤ :=
  w (left (left a)) + w (right (left a)) + w (left (right a)) + w (right (right a))

structure Scale where
  z : Letter → ℤ
  x : Letter → ℤ
  y : Letter → ℤ
  z_bound : ∀ a, -7 ≤ z a ∧ z a ≤ 7
  x_bound : ∀ a, -20 ≤ x a ∧ x a ≤ 20
  y_bound : ∀ a, -56 ≤ y a ∧ y a ≤ 56
  zx : ∀ a, four z a = x a
  xy : ∀ a, four x a = y a
  yxy : ∀ a, four y a = 2*x a + 2*y a

def digitWeight (a : Letter) : ℤ := 12 * (bit a : ℤ) - 7

def firstWeight (a : Letter) : ℤ :=
  match a.val with
  | 1 | 6 => 8 | 4 => 20 | 8 => -4 | _ => -16

def secondWeight (a : Letter) : ℤ :=
  match a.val with
  | 1 | 6 => 20 | 3 => -52 | 4 => 56 | 8 => -4 | _ => -40

def plus : Scale := ⟨digitWeight, firstWeight, secondWeight,
  by decide, by decide, by decide, by decide, by decide, by decide⟩

def minus : Scale := ⟨fun a => -digitWeight a, fun a => -firstWeight a,
  fun a => -secondWeight a, by decide, by decide, by decide, by decide, by decide, by decide⟩

end Ding
