module

public import FBInfo
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open Finset Real
namespace Sharp.FB

variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]

omit [Fintype Z] in
theorem push_comp [DecidableEq Y] [DecidableEq Z]
    (g : Y → Z) (f : X → Y) (p : X → ℝ) :
    push g (push f p) = push (g ∘ f) p := by
  funext z
  have h := pushed_expectation f p (fun y => if g y = z then 1 else 0)
  simpa [push, mul_ite] using h

theorem H_push [DecidableEq Y] (f : X → Y) (p : X → ℝ) :
    H (push f p) = ∑ x, -(p x * log (push f p (f x))) := by
  rw [H, sum_neg_distrib, sum_neg_distrib, pushed_expectation]

theorem H_push_inj [DecidableEq Y] (f : X → Y) (hi : Function.Injective f) (p : X → ℝ) :
    H (push f p) = H p := by
  rw [H_push]
  have e (x : X) : push f p (f x) = p x := by
    classical
    simp [push, hi.eq_iff]
  simp only [e, H]

theorem H_two {p s : X → ℝ} (hp : Law p) (hs : Law s)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * H p + b * H s ≤ H (a • p + b • s) := by
  simp only [H_negMulLog, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply]
  exact sum_le_sum fun x _ => Real.concaveOn_negMulLog.2 (hp.1 x) (hs.1 x) ha hb hab

/-- Normalisation with an arbitrary fallback on a zero-mass fibre. -/
theorem scaled_law {p₀ : X → ℝ} (hp₀ : Law p₀) (g : X → ℝ) (hn : ∀ x, 0 ≤ g x) :
    ∃ s : X → ℝ, Law s ∧ ∀ x, (∑ z, g z) * s x = g x := by
  have hg : 0 ≤ ∑ z, g z := sum_nonneg fun z _ => hn z
  rcases hg.eq_or_lt with h | h
  · refine ⟨p₀,hp₀,fun x => ?_⟩
    have hl := single_le_sum (f:=g) (fun z _ => hn z) (mem_univ x)
    rw [← h, zero_mul]
    exact le_antisymm (hn x) (hl.trans_eq h.symm)
  · refine ⟨fun x => g x / (∑ z, g z),
      ⟨fun x => div_nonneg (hn x) h.le, ?_⟩, fun x => mul_div_cancel₀ _ h.ne'⟩
    rw [← sum_div,div_self h.ne']

def binaryH (a : ℝ) : ℝ := negMulLog a + negMulLog (1-a)

lemma binaryH_upper {a : ℝ} (_ha : 0 ≤ a) (ha' : a ≤ 1) :
    binaryH a ≤ a * (1 - log a) := by
  have h : negMulLog (1-a) ≤ a := by
    rcases ha'.eq_or_lt with he | he
    · simp [he]
    have hb : 0 < 1-a := sub_pos.mpr he
    have ht := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (inv_pos.mpr hb)) hb.le
    rw [Real.log_inv, sub_mul, inv_mul_cancel₀ hb.ne'] at ht
    unfold Real.negMulLog
    linarith
  unfold binaryH
  rw [Real.negMulLog_eq_neg] at h ⊢
  linarith

def pointMass [DecidableEq X] (a : X) (x : X) : ℝ := if a=x then 1 else 0

lemma point_law [DecidableEq X] (a : X) : Law (pointMass a) := by
  refine ⟨fun x => ite_nonneg zero_le_one le_rfl,?_⟩
  simp [pointMass]

/-- Decompose a distribution into an atom and a normalised remainder.
The entropy identity also covers a point mass. -/
theorem split_atom [DecidableEq X] {p : X → ℝ} (hp : Law p) (x : X) :
    ∃ s : X → ℝ, Law s ∧ p x • pointMass x + (1-p x) • s = p ∧
      (1-p x) * H s = H p - binaryH (p x) := by
  let g : X → ℝ := fun z => if x=z then 0 else p z
  have diff (z : X) : g z = p z - if x=z then p z else 0 := by
    by_cases h : x=z <;> simp [g,h]
  have hg : ∑ z, g z = 1-p x := by
    simp only [diff,sum_sub_distrib,hp.2,Fintype.sum_ite_eq]
  obtain ⟨s, hs, he⟩ := scaled_law hp g (fun z => ite_nonneg le_rfl (hp.1 z))
  simp only [hg] at he
  refine ⟨s,hs,?_,?_⟩
  · funext z
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,he]
    by_cases h : x=z <;> simp [g,pointMass,h]
  · have h₁ : (∑ z, negMulLog (g z)) = H p - negMulLog (p x) := by
      have e (z : X) : negMulLog (g z) =
          negMulLog (p z) - if x=z then negMulLog (p z) else 0 := by
        by_cases h : x=z <;> simp [g,h]
      simp only [e,sum_sub_distrib,Fintype.sum_ite_eq,H_negMulLog]
    have h₂ : (∑ z, negMulLog (g z)) = negMulLog (1-p x) + (1-p x) * H s := by
      simp only [← he,negMulLog_mul,sum_add_distrib,← sum_mul,← mul_sum,hs.2,one_mul,H_negMulLog]
    unfold binaryH
    linarith

omit [Fintype Y] in
theorem push_two [DecidableEq Y] (f : X → Y) (p q : X → ℝ) (a b : ℝ) :
    push f (a • p + b • q) = a • push f p + b • push f q := by
  funext z
  simp only [push, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : f x = z <;> simp [h]

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

theorem Coupling.two {p s : X → ℝ} {q : Y → ℝ} {r t : X × Y → ℝ}
    (hr : Coupling p q r) (ht : Coupling s q t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Coupling (a • p + b • s) q (a • r + b • t) := by
  refine ⟨⟨fun z => add_nonneg (mul_nonneg ha (hr.law.1 z))
    (mul_nonneg hb (ht.law.1 z)), ?_⟩, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hr.law.2, ht.law.2, mul_one, hab]
  · rw [push_two,hr.left,ht.left]
  · rw [push_two,hr.right,ht.right,← add_smul,hab,one_smul]

theorem point_maxH (f : X × Y → Z) (x : X) (hin : Function.Injective (fun y => f (x,y)))
    {q : Y → ℝ} (hq : Law q) : H q ≤ maxH f (pointMass x) q := by
  let s : Y → X × Y := fun y => (x,y)
  have hc : Coupling (pointMass x) q (push s q) := by
    refine ⟨hq.pushforward s,?_,?_⟩
    · rw [push_comp]
      funext z
      by_cases h : x=z <;> simp [push,s,pointMass,h,hq.2]
    · exact push_section s Prod.snd (fun _ => rfl) q
  have le := hc.le_maxH f
  rw [push_comp] at le
  exact (H_push_inj (f ∘ s) hin q).symm.le.trans le

/-- The exact atom inequality from the entropy minimiser. -/
theorem atom_inequality {f : X × Y → Z} {p : X → ℝ} {q : Y → ℝ} {θ : ℝ}
    (h : Minimizer f p q θ) (x : X) (hi : Function.Injective (fun y => f (x,y))) :
    p x * (H q / 2 + θ * H p) - (1/2 + θ) * binaryH (p x) ≤ p x * D f p q := by
  obtain ⟨s,hs,hp,hh⟩ := split_atom h.left x
  obtain ⟨r,hr,hr'⟩ := maxH_exists f (point_law x) h.right
  obtain ⟨t,ht,ht'⟩ := maxH_exists f hs h.right
  have ha := h.left.1 x
  have hb := sub_nonneg.mpr (h.left.le_one x)
  have hab : p x + (1-p x) = 1 := by ring
  have hc := hr.two ht ha hb hab
  rw [hp] at hc
  have hmax := hc.le_maxH f
  rw [push_two] at hmax
  have he := (H_two (hr.law.pushforward f) (ht.law.pushforward f) ha hb hab).trans hmax
  rw [hr',ht'] at he
  have hm := mul_le_mul_of_nonneg_left (h.lower_maxH s q hs h.right) hb
  have hx := mul_le_mul_of_nonneg_left (point_maxH f x hi h.right) ha
  have he' := congrArg (fun a => (1/2 + θ) * a) hh
  unfold D
  linarith only [he,hm,hx,he']

theorem atom_log_bound {f : X × Y → Z} {p : X → ℝ} {q : Y → ℝ} {θ : ℝ}
    (h : Minimizer f p q θ) (hθ : 0 ≤ θ) (x : X) (hi : Function.Injective (fun y => f (x,y)))
    (hx : 0 < p x) :
    H q / 2 + θ * H p + (1/2 + θ) * (log (p x) - 1) ≤ D f p q := by
  have ht : 0 ≤ (1:ℝ)/2 + θ := by positivity
  have h₁ := atom_inequality h x hi
  have h₂ := mul_le_mul_of_nonneg_left (binaryH_upper hx.le (h.left.le_one x)) ht
  apply le_of_mul_le_mul_left _ hx
  linarith only [h₁,h₂]

/-- An unnormalised natural-log version with arbitrary entropy deficits.
If H(p) ≥ log a - d and H(q) ≥ log a - d - 2k and D ≤ k,
then each atom of p is at most exp(d + 4k + 1) / a. -/
theorem atom_exp_bound {f : X × Y → Z} {p : X → ℝ} {q : Y → ℝ} {θ a d k : ℝ}
    (h : Minimizer f p q θ) (hθ : 0 ≤ θ) (ha : 0 < a) (hk : 0 ≤ k)
    (hD : D f p q ≤ k) (hp : log a - d ≤ H p) (hq : log a - d - 2*k ≤ H q)
    (x : X) (hi : Function.Injective (fun y => f (x,y))) :
    p x ≤ exp (d + 4*k + 1) / a := by
  rw [le_div_iff₀ ha]
  rcases (h.left.1 x).eq_or_lt with he | he
  · rw [← he, zero_mul]
    exact (exp_pos _).le
  apply (log_le_log_iff (mul_pos he ha) (exp_pos _)).mp
  rw [log_mul he.ne' ha.ne', log_exp]
  apply le_of_mul_le_mul_left _ (show 0 < (1:ℝ)/2 + θ by positivity)
  have h₁ := atom_log_bound h hθ x hi he
  have h₂ := mul_le_mul_of_nonneg_left hp hθ
  have h₃ := mul_nonneg hθ hk
  linarith only [h₁,h₂,h₃,hq,hD]

theorem Coupling.swap {p : X → ℝ} {q : Y → ℝ} {r : X × Y → ℝ}
    (hr : Coupling p q r) : Coupling q p (push Prod.swap r) := by
  refine ⟨hr.law.pushforward _, ?_, ?_⟩
  · rw [push_comp]
    exact hr.right
  · rw [push_comp]
    exact hr.left

lemma maxH_swap (f : X × Y → Z) {p : X → ℝ} {q : Y → ℝ} (hp : Law p) (hq : Law q) :
    maxH (f ∘ Prod.swap) q p = maxH f p q := by
  apply le_antisymm
  · obtain ⟨r,hr,he⟩ := maxH_exists (f ∘ Prod.swap) hq hp
    have h := hr.swap.le_maxH f
    rwa [push_comp,he] at h
  · obtain ⟨r,hr,he⟩ := maxH_exists f hp hq
    have h := hr.swap.le_maxH (f ∘ Prod.swap)
    rw [push_comp] at h
    change H (push f r) ≤ _ at h
    rwa [he] at h

theorem D_swap (f : X × Y → Z) {p : X → ℝ} {q : Y → ℝ} (hp : Law p) (hq : Law q) :
    D (f ∘ Prod.swap) q p = D f p q := by
  rw [D,D,maxH_swap f hp hq,add_comm (H p)]

theorem Minimizer.swap {f : X × Y → Z} {p : X → ℝ} {q : Y → ℝ} {θ : ℝ}
    (h : Minimizer f p q θ) : Minimizer (f ∘ Prod.swap) q p θ := by
  refine ⟨h.right,h.left,?_⟩
  intro t s ht hs
  rw [D_swap f h.left h.right,D_swap f hs ht,add_comm (H t),add_comm (H q)]
  exact h.lower s t hs ht

omit [DecidableEq X] in
lemma H_le_card {p : X → ℝ} (hp : Law p) : H p ≤ log (Fintype.card X) := by
  simpa using gibbs_upper p (fun _ => 0) hp

lemma log_two_lower : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at h
  linarith

/-- The numerical peak bound in the manuscript, where k and L are measured in bits. -/
theorem atom_bound {f : X × Y → Z} {p : X → ℝ} {q : Y → ℝ} {θ k L : ℝ}
    (h : Minimizer f p q θ) (hθ : 0 ≤ θ) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hD : D f p q ≤ k * log 2)
    (hloss : log (Fintype.card X) + log (Fintype.card Y) - H p - H q ≤ 1000*k*L*log 2)
    (hratio : log (Fintype.card X) - log (Fintype.card Y) ≤ 2*k*log 2)
    (x : X) (hi : Function.Injective (fun y => f (x,y))) :
    p x ≤ (2:ℝ)^(1100*k*L) / (Fintype.card X : ℝ) := by
  have hcard : (0:ℝ) < Fintype.card X := by
    exact_mod_cast Fintype.card_pos_iff.mpr (by obtain ⟨z,_⟩ := h.left.full; exact ⟨z⟩)
  have hk0 : 1/2 ≤ k*log 2 :=
    log_two_lower.trans (le_mul_of_one_le_left (by linarith only [log_two_lower]) hk)
  have hL0 := le_mul_of_one_le_right (show 0 ≤ k*log 2 by linarith) hL
  apply (atom_exp_bound (d:=1000*k*L*log 2) h hθ hcard (by linarith only [hk0]) hD
    (by linarith only [hloss,H_le_card h.right])
    (by linarith only [hloss, H_le_card h.left,hratio]) x hi).trans
  apply div_le_div_of_nonneg_right _ hcard.le
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.exp_le_exp]
  linarith only [hL0,hk0]

theorem atom_bound_right {f : X × Y → Z} {p : X → ℝ} {q : Y → ℝ} {θ k L : ℝ}
    (h : Minimizer f p q θ) (hθ : 0 ≤ θ) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hD : D f p q ≤ k * log 2)
    (hloss : log (Fintype.card X) + log (Fintype.card Y) - H p - H q ≤ 1000*k*L*log 2)
    (hratio : log (Fintype.card Y) - log (Fintype.card X) ≤ 2*k*log 2)
    (y : Y) (hi : Function.Injective (fun x => f (x,y))) :
    q y ≤ (2:ℝ)^(1100*k*L) / (Fintype.card Y : ℝ) :=
  atom_bound h.swap hθ hk hL (by rw [D_swap f h.left h.right]; exact hD)
    (by linarith only [hloss]) hratio y hi

end Sharp.FB

#print axioms Sharp.FB.atom_inequality
#print axioms Sharp.FB.atom_bound
#print axioms Sharp.FB.atom_bound_right

