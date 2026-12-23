module

public import FBSeparation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
open Finset Real
namespace Sharp.FB
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

lemma Law.full {p : X → ℝ} (hp : Law p) : (univ : Finset X).Nonempty := by
  by_contra he
  have ht := hp.2
  rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at ht
  exact zero_ne_one ht

lemma Law.pushforward [DecidableEq Y] (f : X → Y) {p : X → ℝ} (hp : Law p) :
    Law (push f p) := by
  constructor
  · exact fun _ => sum_nonneg (fun i _ => ite_nonneg (hp.1 i) le_rfl)
  · simp only [push]
    rw [sum_comm]
    simpa using hp.2

lemma pushed_expectation [DecidableEq Y] (f : X → Y) (p : X → ℝ) (u : Y → ℝ) :
    ∑ y, push f p y * u y = ∑ x, p x * u (f x) := by
  simp only [push,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => Fintype.sum_ite_eq _ _

lemma push_section [DecidableEq X] [DecidableEq Y] (s : X → Y) (f : Y → X)
    (hs : ∀ x, f (s x) = x) (p : X → ℝ) :
    push f (push s p) = p := by
  funext i
  have h := pushed_expectation s p (fun y => if f y = i then 1 else 0)
  simpa [push,hs,mul_ite] using h

private lemma gibbs_point (u : ℝ) {p S : ℝ} (hp : 0 ≤ p) (hS : 0 < S) :
    p*u + -(p*log p) ≤ p*log S + (exp u / S - p) := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    simpa using (div_nonneg (exp_pos u).le hS.le)
  have ht := mul_le_mul_of_nonneg_right
    (log_le_sub_one_of_pos (show 0 < exp u / S / p by positivity)) h.le
  rw [log_div (by positivity) h.ne', log_div (exp_pos u).ne' hS.ne', log_exp,
    sub_mul (_ / _ / _) 1 p,div_mul_cancel₀ _ h.ne'] at ht
  linarith

/-- Variational upper bound for entropy with a prescribed potential. -/
theorem gibbs_upper (p u : X → ℝ) (hp : Law p) :
    (∑ x, p x*u x) + H p ≤ log (∑ x, exp (u x)) := by
  let S := ∑ x, exp (u x)
  have hs : 0 < S := sum_pos (fun i _ => exp_pos _) hp.full
  have t := sum_le_sum (s:=univ) (fun x _ => gibbs_point (u x) (hp.1 x) hs)
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← sum_div,← sum_mul,hp.2] at t
  have he : (∑ x, exp (u x))/S = 1 := div_self hs.ne'
  rw [he,sub_self,add_zero,one_mul] at t
  exact t

/-- Normalised exponential weights achieve the bound. -/
theorem gibbs_attain (u : X → ℝ) (hne : (univ : Finset X).Nonempty) :
    ∃ p : X → ℝ, Law p ∧ (∑ x, p x*u x) + H p = log (∑ x, exp (u x)) := by
  let S := ∑ x, exp (u x)
  let p (x : X) := exp (u x)/S
  have hs : 0 < S := sum_pos (fun i _ => exp_pos _) hne
  have hp : Law p := by
    constructor
    · intro x
      exact div_nonneg (exp_pos _).le hs.le
    · unfold p
      rw [← sum_div]
      exact div_self hs.ne'
  refine ⟨p,hp,?_⟩
  unfold H
  rw [← sum_add_distrib]
  calc
    _ = ∑ x, p x * log S := by
      refine sum_congr rfl fun x _ => ?_
      have he : log (p x) = u x - log S := by
        unfold p
        rw [log_div (exp_pos _).ne' hs.ne',log_exp]
      rw [he]
      ring
    _ = _ := by rw [← sum_mul,hp.2,one_mul]

/-- A maximum-cost choice in each fibre reduces the coupling dual
to the partition function of the fibre maxima. -/
theorem of_partition_function [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (f : X × Y → Z) (sur : Function.Surjective f)
    (p : X → ℝ) (q : Y → ℝ) (C : ℝ) (hp : Law p) (hq : Law q)
    (dual : ∀ (u : X → ℝ) (v : Y → ℝ) (w : Z → ℝ),
       (∀ x y, u x + v y ≤ w (f (x,y))) →
       (∑ x, p x*u x) + (∑ y, q y*v y) + C ≤ log (∑ z, exp (w z))) :
    ∃ r : X × Y → ℝ, Law r ∧ push Prod.fst r = p ∧ push Prod.snd r = q ∧
      C ≤ H (push f r) := by
  apply entropy_separation f p q C hp hq
  intro u v
  let cost (a : X × Y) := u a.1 + v a.2
  have pick (z : Z) : ∃ b : X × Y, f b = z ∧ ∀ a, f a = z → cost a ≤ cost b := by
    let S := univ.filter (fun a => f a = z)
    obtain ⟨a,ha⟩ := sur z
    obtain ⟨b,hb,hc⟩ := S.exists_max_image cost ⟨a,by simp [S,ha]⟩
    exact ⟨b,(mem_filter.mp hb).2,fun i hi => hc i (by simp [S,hi])⟩
  choose s hs hm using pick
  let w (z : Z) := cost (s z)
  have bd := dual u v w (fun x y => hm _ (x,y) rfl)
  obtain ⟨x,_⟩ := hp.full
  obtain ⟨y,_⟩ := hq.full
  obtain ⟨a,ha,he⟩ := gibbs_attain w ⟨f (x,y),mem_univ _⟩
  refine ⟨push s a,ha.pushforward s,?_⟩
  change _ ≤ (∑ b, push s a b * cost b) + H (push f (push s a))
  rw [push_section s f hs,pushed_expectation]
  exact bd.trans_eq he.symm

end Sharp.FB

#print axioms Sharp.FB.of_partition_function
