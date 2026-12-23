module
public import Dense50.UniversalOrderMin
public import Dense50.UniversalOrderChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Selection of one lattice point for all tests from finite weighted averages. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section
open Finset
namespace Dense50
namespace UnivOrder

variable {X : Type} [Fintype X]

omit [Fintype X] in
lemma some_positive {s : Finset X} {p : X → ℝ} (h : 0 < ∑ x ∈ s, p x) :
    ∃ x ∈ s, 0 < p x := by
  by_contra! hn
  exact h.not_ge (sum_nonpos hn)

/-- Markov's inequality in the form needed for the rank threshold.
The strict inequality on the complement includes the case of zero budget. -/
lemma lower_half (r p : X → ℝ) (R : ℝ) (hr : ∀ x, 0 ≤ r x) (hR : 0 ≤ R)
    (hp : p ∈ admissible r R) :
    1/2 ≤ ∑ x ∈ univ.filter (fun x => r x ≤ 2*R), p x := by
  by_contra! hsmall
  let high := univ.filter (fun x => ¬ r x ≤ 2*R)
  have hh : 1/2 < ∑ x ∈ high, p x := by
    have h := sum_filter_add_sum_filter_not univ (fun x => r x ≤ 2*R) p
    rw [hp.2.1] at h
    unfold high
    linarith only [h,hsmall]
  obtain ⟨z,hz,hpZ⟩ := some_positive (lt_trans (by norm_num) hh)
  have hi (x) (hx : x ∈ high) : 2*R < r x :=
    lt_of_not_ge (mem_filter.mp hx).2
  have hgt : ∑ x ∈ high, p x * (2*R) < ∑ x ∈ high, p x * r x :=
    sum_lt_sum (fun x hx => mul_le_mul_of_nonneg_left (hi x hx).le (hp.1 x))
      ⟨z,hz,mul_lt_mul_of_pos_left (hi z hz) hpZ⟩
  rw [← sum_mul] at hgt
  have hle : ∑ x ∈ high, p x * r x ≤ av p r :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => mul_nonneg (hp.1 x) (hr x))
  linarith only [hgt,hle,hp.2.2,mul_le_mul_of_nonneg_right hh.le hR]

/-- In a chain take the greatest supported point of rank at most twice the
budget. The mass below it is at least half, so all decreasing losses there are
bounded by twice their expectations. -/
lemma chain_point [PartialOrder X] (r p : X → ℝ) (R : ℝ)
    (hr : ∀ x, 0 ≤ r x) (rs : StrictMono r) (hR : 0 ≤ R)
    (hp : p ∈ admissible r R)
    (chain : ∀ x y, 0 < p x → 0 < p y → x ≤ y ∨ y ≤ x) :
    ∃ x, r x ≤ 2*R ∧ ∀ f : X → ℝ, (∀ y, 0 ≤ f y) → Antitone f →
      f x ≤ 2 * av p f := by
  classical
  let low := univ.filter (fun x => r x ≤ 2*R)
  have hl : 1/2 ≤ ∑ x ∈ low, p x := lower_half r p R hr hR hp
  obtain ⟨z,hz,hpz⟩ := some_positive (lt_of_lt_of_le (by norm_num) hl)
  let good := low.filter (fun x => 0 < p x)
  have hne : good.Nonempty := ⟨z,mem_filter.mpr ⟨hz,hpz⟩⟩
  obtain ⟨x,hx,hmax⟩ := exists_max_image good r hne
  obtain ⟨hxlo,hpx⟩ := mem_filter.mp hx
  refine ⟨x,(mem_filter.mp hxlo).2,fun f hf hd => ?_⟩
  have hle : ∑ y ∈ low, p y * f x ≤ ∑ y ∈ low, p y * f y := by
    refine sum_le_sum (fun y hy => ?_)
    rcases (hp.1 y).eq_or_lt with he | hpy
    · simp only [← he,zero_mul,le_refl]
    apply mul_le_mul_of_nonneg_left _ hpy.le
    apply hd
    rcases chain y x hpy hpx with hyx | hxy
    · exact hyx
    by_contra hn
    exact (rs (lt_of_le_not_ge hxy hn)).not_ge (hmax y (mem_filter.mpr ⟨hy,hpy⟩))
  rw [← sum_mul] at hle
  have hsum : ∑ y ∈ low, p y * f y ≤ av p f :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => mul_nonneg (hp.1 y) (hf y))
  linarith only [hle,hsum,mul_le_mul_of_nonneg_right hl (hf x)]

end UnivOrder
open UnivOrder

/-- A finite lattice with a strictly increasing nonnegative modular rank and
nonnegative antitone submodular tests admits one point satisfying all tests,
with factor two in both the budget and the bounds. The tests can be indexed
by an arbitrary type. In a purported counterexample it suffices to use one
failing test per lattice point of rank at most twice the budget. -/
theorem simultaneous {X : Type} [Fintype X] [Lattice X] {J : Type}
    (r : X → ℝ) (g : J → X → ℝ) (cost : J → ℝ) (R : ℝ)
    (r0 : ∀ x, 0 ≤ r x) (rs : StrictMono r)
    (rm : ∀ x y, r (x ⊓ y) + r (x ⊔ y) = r x + r y)
    (g0 : ∀ j x, 0 ≤ g j x) (gd : ∀ j, Antitone (g j))
    (gs : ∀ j x y, g j (x ⊓ y) + g j (x ⊔ y) ≤ g j x + g j y)
    (hR : 0 ≤ R) (init : ∃ x, r x ≤ R)
    (step : ∀ (I : Type) [Fintype I] (a : I → J) (w : I → ℝ),
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      ∃ x, r x ≤ R ∧ (∑ i, w i * g (a i) x) ≤ ∑ i, w i * cost (a i)) :
    ∃ x, r x ≤ 2*R ∧ ∀ j, g j x ≤ 2*cost j := by
  classical
  by_contra! bad
  let I := {x : X // r x ≤ 2*R}
  have hbad : ∀ x : I, ∃ j, 2*cost j < g j x.val := fun x => bad x.val x.property
  let a (i : I) := Classical.choose (hbad i)
  let f (i : I) := g (a i)
  let c (i : I) := cost (a i)
  obtain ⟨p,hp,hc,hchain⟩ := uncross r R f c rs rm (fun i => gs (a i))
    (minimax r R f c init (step I a))
  obtain ⟨x,hx,hall⟩ := chain_point r p R r0 rs hR hp hchain
  let i : I := ⟨x,hx⟩
  have hle := (hall (f i) (g0 (a i)) (gd (a i))).trans
    (mul_le_mul_of_nonneg_left (hc i) (by norm_num))
  exact (Classical.choose_spec (hbad i)).not_ge hle

#print axioms simultaneous

end Dense50
