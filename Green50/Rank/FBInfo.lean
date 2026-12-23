module

public import FBGibbs
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open Finset Real
namespace Sharp.FB

/-!
All laws are finite. Entropies are in nats. The table `f` may encode
a sum on a finite pair of subsets of an infinite group.
-/

variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]

theorem Law.le_one {p : X → ℝ} (hp : Law p) (x : X) : p x ≤ 1 :=
  (single_le_sum (f := p) (fun i _ => hp.1 i) (mem_univ x)).trans_eq hp.2

theorem compact_laws (X : Type) [Fintype X] : IsCompact {p : X → ℝ | Law p} := by
  have hc : IsCompact (Set.Icc (0 : X → ℝ) 1) := isCompact_Icc
  have hs : IsClosed {p : X → ℝ | ∑ x, p x = 1} :=
    isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
  have e : {p : X → ℝ | Law p} = Set.Icc (0 : X → ℝ) 1 ∩ {p | ∑ x, p x = 1} := by
    ext p
    exact ⟨fun hp => ⟨⟨hp.1,Law.le_one hp⟩,hp.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
  rw [e]
  exact hc.inter_right hs

omit [Fintype Z] in
theorem continuous_push [DecidableEq Z] (f : X → Z) : Continuous (push f) := by
  apply continuous_pi
  intro z
  apply continuous_finsetSum
  intro x _
  by_cases h : f x = z
  · simp only [ite_eq_left h]
    exact continuous_apply x
  · simp only [ite_eq_right h]
    exact continuous_const

theorem H_negMulLog (p : X → ℝ) : H p = ∑ x, Real.negMulLog (p x) := by
  simp only [H, Real.negMulLog_eq_neg]

theorem continuous_H (X : Type) [Fintype X] : Continuous (H : (X → ℝ) → ℝ) := by
  rw [show (H : (X → ℝ) → ℝ) = (fun p => ∑ x, Real.negMulLog (p x)) from funext H_negMulLog]
  exact continuous_finsetSum _ fun x _ => Real.continuous_negMulLog.comp (continuous_apply x)

def independent (p : X → ℝ) (q : Y → ℝ) (a : X × Y) : ℝ := p a.1 * q a.2

def mixture (w : J → ℝ) (r : J → X → ℝ) (x : X) : ℝ := ∑ j, w j * r j x

theorem Law.mix {w : J → ℝ} (hw : Law w) {r : J → X → ℝ} (hr : ∀ j, Law (r j)) :
    Law (mixture w r) := by
  constructor
  · exact fun x => sum_nonneg fun j _ => mul_nonneg (hw.1 _) ((hr j).1 x)
  · simp only [mixture]
    rw [sum_comm]
    simp only [← mul_sum,(hr _).2,mul_one,hw.2]

omit [Fintype X] in
theorem mix_const {w : J → ℝ} (hw : Law w) (p : X → ℝ) :
    mixture w (fun _ => p) = p := by
  funext x
  simp only [mixture, ← sum_mul, hw.2, one_mul]

omit [Fintype Z] in
theorem push_mixture [DecidableEq Z] (f : X → Z) (w : J → ℝ) (r : J → X → ℝ) :
    push f (mixture w r) = mixture w (fun j => push f (r j)) := by
  funext z
  simp only [push,mixture,mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun j x => w j * if f x = z then r j x else 0)]
  apply sum_congr rfl
  intro x _
  by_cases h : f x = z <;> simp [h]

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

structure Coupling (p : X → ℝ) (q : Y → ℝ) (r : X × Y → ℝ) : Prop where
  law : Law r
  left : push Prod.fst r = p
  right : push Prod.snd r = q

theorem independent_couples {p : X → ℝ} {q : Y → ℝ} (hp : Law p) (hq : Law q) :
    Coupling p q (independent p q) := by
  refine ⟨⟨fun a => mul_nonneg (hp.1 _) (hq.1 _), ?_⟩, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [independent,← mul_sum, hq.2, mul_one, hp.2]
  · funext x
    simp only [push,independent,Fintype.sum_prod_type_right,Fintype.sum_ite_eq',← mul_sum,
      hq.2,mul_one]
  · funext y
    simp only [push,independent,Fintype.sum_prod_type,Fintype.sum_ite_eq',← sum_mul,
      hp.2,one_mul]

theorem mix_couples {w : J → ℝ} (hw : Law w) {p : J → X → ℝ} {q : J → Y → ℝ}
    {r : J → X × Y → ℝ} (hr : ∀ j, Coupling (p j) (q j) (r j)) :
    Coupling (mixture w p) (mixture w q) (mixture w r) := by
  refine ⟨hw.mix (fun j => (hr j).law), ?_, ?_⟩
  · simp only [push_mixture,(hr _).left]
  · simp only [push_mixture,(hr _).right]

theorem compact_couplings (p : X → ℝ) (q : Y → ℝ) :
    IsCompact {r : X × Y → ℝ | Coupling p q r} := by
  have e : {r : X × Y → ℝ | Coupling p q r} =
      {r | Law r} ∩ {r | push Prod.fst r = p} ∩ {r | push Prod.snd r = q} := by
    ext r
    exact ⟨fun h => ⟨⟨h.law,h.left⟩,h.right⟩, fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [e]
  exact ((compact_laws _).inter_right (isClosed_eq (continuous_push Prod.fst)
    continuous_const)).inter_right (isClosed_eq (continuous_push Prod.snd) continuous_const)

/-- Maximum entropy on the finite polytope of couplings. -/
def maxH (f : X × Y → Z) (p : X → ℝ) (q : Y → ℝ) : ℝ :=
  sSup ((fun r => H (push f r)) '' {r | Coupling p q r})

theorem maxH_exists (f : X × Y → Z) {p : X → ℝ} {q : Y → ℝ}
    (hp : Law p) (hq : Law q) :
    ∃ r : X × Y → ℝ, Coupling p q r ∧ H (push f r) = maxH f p q := by
  exact ((compact_couplings p q).image ((continuous_H Z).comp (continuous_push f))).sSup_mem
    ⟨_, ⟨_, independent_couples hp hq, rfl⟩⟩

theorem Coupling.le_maxH {p : X → ℝ} {q : Y → ℝ} {r : X × Y → ℝ}
    (hr : Coupling p q r) (f : X × Y → Z) :
    H (push f r) ≤ maxH f p q := by
  exact le_csSup ((compact_couplings p q).image
    ((continuous_H Z).comp (continuous_push f))).bddAbove ⟨_,hr,rfl⟩

def D (f : X × Y → Z) (p : X → ℝ) (q : Y → ℝ) : ℝ :=
  maxH f p q - (H p + H q) / 2

/-- The constants log |A| and log |B| in the objective cancel. -/
structure Minimizer (f : X × Y → Z) (p : X → ℝ) (q : Y → ℝ) (θ : ℝ) : Prop where
  left : Law p
  right : Law q
  lower : ∀ s t, Law s → Law t →
    D f p q - θ * (H p + H q) ≤ D f s t - θ * (H s + H t)

theorem Minimizer.lower_maxH {f : X × Y → Z} {p : X → ℝ} {q : Y → ℝ} {θ : ℝ}
    (h : Minimizer f p q θ) (s : X → ℝ) (t : Y → ℝ) (hs : Law s) (ht : Law t) :
    maxH f p q - (1/2 + θ) * (H p + H q) ≤
      maxH f s t - (1/2 + θ) * (H s + H t) := by
  have h' := h.lower s t hs ht
  unfold D at h'
  linarith

/-- Mutual information for the joint law with weights w and conditional laws r. -/
def info (w : J → ℝ) (r : J → X → ℝ) : ℝ :=
  H (mixture w r) - ∑ j, w j * H (r j)

omit [DecidableEq X] in
theorem info_const {w : J → ℝ} (hw : Law w) (p : X → ℝ) :
    info w (fun _ => p) = 0 := by
  simp only [info, mix_const hw, ← sum_mul, hw.2, one_mul, sub_self]

/-- Information about any common finite label in an output made with conditionally
optimal couplings. Both conditional marginals are allowed to vary. -/
theorem information_joint {f : X × Y → Z} {p : X → ℝ} {q : Y → ℝ} {θ : ℝ}
    (h : Minimizer f p q θ) {w : J → ℝ} (hw : Law w)
    (s : J → X → ℝ) (t : J → Y → ℝ) (r : J → X × Y → ℝ)
    (hs : ∀ j, Law (s j)) (ht : ∀ j, Law (t j))
    (hp : mixture w s = p) (hq : mixture w t = q)
    (hr : ∀ j, Coupling (s j) (t j) (r j))
    (ho : ∀ j, H (push f (r j)) = maxH f (s j) (t j)) :
    info w (fun j => push f (r j)) ≤ (1/2 + θ) * (info w s + info w t) := by
  have hc := mix_couples hw hr
  rw [hp,hq] at hc
  have hu := hc.le_maxH f
  rw [push_mixture] at hu
  have hx (j : J) :
      w j * (maxH f p q - (1/2 + θ) * (H p + H q)) ≤
        w j * maxH f (s j) (t j) - (1/2 + θ) * (w j * H (s j) + w j * H (t j)) := by
    apply (mul_le_mul_of_nonneg_left (h.lower_maxH _ _ (hs j) (ht j)) (hw.1 j)).trans_eq
    ring
  have he := sum_le_sum (s:=univ) (fun j _ => hx j)
  rw [← sum_mul, hw.2, one_mul, sum_sub_distrib, ← mul_sum, sum_add_distrib] at he
  simp only [info, hp, hq, ho]
  linarith

/-- The information lemma for a side variable J jointly distributed with the first
input. The other marginal is held fixed in every conditional coupling. -/
theorem information_retained {f : X × Y → Z} {p : X → ℝ} {q : Y → ℝ} {θ : ℝ}
    (h : Minimizer f p q θ) {w : J → ℝ} (hw : Law w)
    (s : J → X → ℝ) (r : J → X × Y → ℝ)
    (hs : ∀ j, Law (s j)) (hp : mixture w s = p)
    (hr : ∀ j, Coupling (s j) q (r j))
    (ho : ∀ j, H (push f (r j)) = maxH f (s j) q) :
    info w (fun j => push f (r j)) ≤ (1/2 + θ) * info w s := by
  simpa only [info_const hw, add_zero] using information_joint h hw s (fun _ => q) r
    hs (fun _ => h.right) hp (mix_const hw q) hr ho

theorem information_retained_right {f : X × Y → Z} {p : X → ℝ} {q : Y → ℝ} {θ : ℝ}
    (h : Minimizer f p q θ) {w : J → ℝ} (hw : Law w)
    (t : J → Y → ℝ) (r : J → X × Y → ℝ)
    (ht : ∀ j, Law (t j)) (hq : mixture w t = q)
    (hr : ∀ j, Coupling p (t j) (r j))
    (ho : ∀ j, H (push f (r j)) = maxH f p (t j)) :
    info w (fun j => push f (r j)) ≤ (1/2 + θ) * info w t := by
  simpa only [info_const hw, zero_add] using information_joint h hw (fun _ => p) t r
    (fun _ => h.left) ht (mix_const hw p) hq hr ho

theorem exists_information_retained {f : X × Y → Z} {p : X → ℝ} {q : Y → ℝ} {θ : ℝ}
    (h : Minimizer f p q θ) {w : J → ℝ} (hw : Law w)
    (s : J → X → ℝ) (hs : ∀ j, Law (s j)) (hp : mixture w s = p) :
    ∃ r : J → X × Y → ℝ, (∀ j, Coupling (s j) q (r j)) ∧
      (∀ j, H (push f (r j)) = maxH f (s j) q) ∧
      info w (fun j => push f (r j)) ≤ (1/2 + θ) * info w s := by
  choose r hr ho using fun j => maxH_exists f (hs j) h.right
  exact ⟨r,hr,ho,information_retained h hw s r hs hp hr ho⟩

omit [DecidableEq X] in
theorem H_mixture {w : J → ℝ} (hw : Law w) {s : J → X → ℝ} (hs : ∀ j, Law (s j)) :
    ∑ j, w j * H (s j) ≤ H (mixture w s) := by
  simp only [H_negMulLog, mul_sum, mixture]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  exact Real.concaveOn_negMulLog.le_map_sum (p:=fun j => s j x)
    (fun j _ => hw.1 j) hw.2 (fun j _ => (hs j).1 x)

omit [DecidableEq X] in
theorem entropy_nonneg {p : X → ℝ} (hp : Law p) : 0 ≤ H p := by
  rw [H_negMulLog]
  exact sum_nonneg fun x _ => Real.negMulLog_nonneg (hp.1 x) (hp.le_one x)

end Sharp.FB

#print axioms Sharp.FB.information_retained
#print axioms Sharp.FB.information_retained_right
#print axioms Sharp.FB.exists_information_retained

