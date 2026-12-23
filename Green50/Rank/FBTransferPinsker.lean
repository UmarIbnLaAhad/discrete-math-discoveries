module

public import FBTransferGlue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open Finset Real
namespace Sharp.FB

variable {X Y : Type} [Fintype X] [Fintype Y]

private theorem entropy_hellinger {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : 0 < p → 0 < q) :
    (√q - √p)^2 ≤ p * (-log q) - -(p * log p) + (q-p) := by
  rcases hp.eq_or_lt with he | he
  · simp [← he,Real.sq_sqrt hq]
  have hq' := h he
  have ht := log_le_sub_one_of_pos
    (div_pos (Real.sqrt_pos.mpr hq') (Real.sqrt_pos.mpr he))
  have hs := mul_le_mul_of_nonneg_right ht hp
  rw [log_div (by positivity) (by positivity),log_sqrt hq,log_sqrt hp,sub_mul (_ / _) 1 p]
    at hs
  have hd : √q / √p * p = √q * √p := by
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity : √p ≠ 0),mul_assoc,Real.mul_self_sqrt hp]
  rw [hd] at hs
  linarith only [hs,Real.sq_sqrt hp,Real.sq_sqrt hq]

/-- A Hellinger estimate for the change in probability of any one event. -/
theorem event_pinsker {p q : X → ℝ} (hp : Law p) (hq : Law q)
    (h : ∀ x, 0 < p x → 0 < q x) (E : X → Bool) :
    (event q E - event p E)^2 ≤ (∑ x, p x * (-log (q x))) - H p := by
  let f (x : X) := √(q x) - √(p x)
  let g (x : X) := if E x then √(q x) + √(p x) else -(√(q x) + √(p x))
  have hf : ∑ x, f x ^ 2 ≤ (∑ x, p x * (-log (q x))) - H p := by
    have t := sum_le_sum (s:=univ) fun x _ => entropy_hellinger (hp.1 x) (hq.1 x) (h x)
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,hp.2,hq.2,sub_self,add_zero] at t
    exact t
  have hg : ∑ x, g x ^ 2 ≤ 4 := by
    have le (x : X) : g x ^ 2 ≤ 2 * (q x + p x) := by
      cases hh : E x <;> simp only [g, hh, ↓reduceIte, Bool.false_eq_true, neg_sq] <;>
        linarith only [Real.sq_sqrt (hq.1 x),Real.sq_sqrt (hp.1 x),
          sq_nonneg (√(q x) - √(p x))]
    apply (sum_le_sum (s:=univ) fun x _ => le x).trans
    rw [← mul_sum,sum_add_distrib,hp.2,hq.2]
    norm_num
  have he : ∑ x, f x * g x = 2 * (event q E - event p E) := by
    have e (x : X) : f x * g x = 2 *
        ((q x * if E x then 1 else 0) - (p x * if E x then 1 else 0)) - (q x - p x) := by
      cases hh : E x <;> simp only [f,g,hh, ↓reduceIte, Bool.false_eq_true] <;>
        linarith only [Real.sq_sqrt (hq.1 x),Real.sq_sqrt (hp.1 x)]
    simp only [e,event_eq,sum_sub_distrib,← mul_sum,hq.2,hp.2,sub_self,sub_zero]
  have c := (sum_mul_sq_le_sq_mul_sq univ f g).trans
    (mul_le_mul_of_nonneg_left hg (sum_nonneg fun x _ => sq_nonneg (f x)))
  rw [he] at c
  linarith only [c,hf]

variable [DecidableEq X] [DecidableEq Y]

theorem relative_MI {p : X → ℝ} {q : Y → ℝ} {r : X × Y → ℝ} (hr : Coupling p q r) :
    (∑ z, r z * (-log (independent p q z))) - H r = MI p q r := by
  have he (z : X × Y) :
      r z * (-log (independent p q z)) = r z * (-log (p z.1)) + r z * (-log (q z.2)) := by
    rcases (hr.law.1 z).eq_or_lt with h | h
    · simp [← h]
    have hl : 0 < p z.1 := by
      rw [← hr.left]
      exact h.trans_le (le_push_self hr.law _ _)
    have hu : 0 < q z.2 := by
      rw [← hr.right]
      exact h.trans_le (le_push_self hr.law _ _)
    rw [independent,log_mul hl.ne' hu.ne']
    ring
  simp only [he,sum_add_distrib]
  rw [← pushed_expectation Prod.fst r (fun x => -log (p x)),
    ← pushed_expectation Prod.snd r (fun y => -log (q y)),hr.left,hr.right]
  simp only [MI,H_log]

/-- Replacing a coupling by the independent pair changes any one event's
probability by at most the square root of the mutual information, in nats. -/
theorem independent_event {p : X → ℝ} {q : Y → ℝ} {r : X × Y → ℝ}
    (hr : Coupling p q r) (E : X × Y → Bool) :
    (event (independent p q) E - event r E)^2 ≤ MI p q r := by
  have hp : Law p := hr.left ▸ hr.law.pushforward Prod.fst
  have hq : Law q := hr.right ▸ hr.law.pushforward Prod.snd
  rw [← relative_MI hr]
  apply event_pinsker hr.law (independent_couples hp hq).law
  intro z hz
  unfold independent
  rw [← hr.left,← hr.right]
  exact mul_pos (hz.trans_le (le_push_self hr.law _ _)) (hz.trans_le (le_push_self hr.law _ _))

end Sharp.FB

#print axioms Sharp.FB.event_pinsker
#print axioms Sharp.FB.independent_event

