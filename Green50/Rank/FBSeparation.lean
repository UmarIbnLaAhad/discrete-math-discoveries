module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Tactic.FunProp

@[expose] public noncomputable section
namespace Sharp.FB
open Finset

def Law {X : Type} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def H {X : Type} [Fintype X] (p : X → ℝ) : ℝ :=
  ∑ x, -(p x * Real.log (p x))

def push {X Z : Type} [Fintype X] [DecidableEq Z] (f : X → Z) (p : X → ℝ) (z : Z) : ℝ :=
  ∑ x, if f x = z then p x else 0

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

omit [DecidableEq X] in
private theorem law_mix (p q : X → ℝ) (hp : Law p) (hq : Law q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Law (a • p + b • q) := by
  constructor
  · intro x
    exact add_nonneg (mul_nonneg ha (hp.1 x)) (mul_nonneg hb (hq.1 x))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hp.2, hq.2, mul_one, hab]

private theorem law_compact (X : Type) [Fintype X] : IsCompact {p : X → ℝ | Law p} := by
  have hc : IsCompact (Set.Icc (0 : X → ℝ) 1) := isCompact_Icc
  have hs : IsClosed {p : X → ℝ | ∑ x, p x = 1} :=
    isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
  have e : {p : X → ℝ | Law p} = Set.Icc (0 : X → ℝ) 1 ∩ {p | ∑ x, p x = 1} := by
    ext p
    constructor
    · intro hp
      change Law p at hp
      refine ⟨⟨hp.1, fun x => ?_⟩, hp.2⟩
      exact (single_le_sum (f := p) (fun i _ => hp.1 i) (mem_univ x)).trans_eq hp.2
    · intro hp
      exact ⟨hp.1.1, hp.2⟩
  rw [e]
  exact hc.inter_right hs

omit [DecidableEq X] [Fintype Z] in
private theorem push_linear (f : X → Z) (p q : X → ℝ) (a b : ℝ) :
    push f (a • p + b • q) = a • push f p + b • push f q := by
  funext z
  simp only [push, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : f x = z <;> simp [h]

omit [DecidableEq X] [Fintype Z] in
private theorem push_nonneg (f : X → Z) {p : X → ℝ} (hp : Law p) (z : Z) :
    0 ≤ push f p z :=
  sum_nonneg fun x _ => ite_nonneg (hp.1 x) le_rfl

omit [DecidableEq X] [Fintype Z] in
private theorem push_continuous (f : X → Z) : Continuous (push f) := by
  apply continuous_pi
  intro z
  apply continuous_finsetSum
  intro x _
  by_cases h : f x = z
  · simp only [ite_eq_left h]
    exact continuous_apply x
  · simp only [ite_eq_right h]
    exact continuous_const

omit [DecidableEq X] in
private theorem H_eq (p : X → ℝ) : H p = ∑ x, Real.negMulLog (p x) := by
  simp only [H, Real.negMulLog_eq_neg]

private theorem H_continuous (X : Type) [Fintype X] : Continuous (fun p : X → ℝ => H p) := by
  rw [show (H : (X → ℝ) → ℝ) = (fun p => ∑ x, Real.negMulLog (p x)) from funext H_eq]
  exact continuous_finsetSum _ fun x _ => Real.continuous_negMulLog.comp (continuous_apply x)

omit [DecidableEq X] in
private theorem H_mix (f : X → Z) (p q : X → ℝ) (hp : Law p) (hq : Law q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * H (push f p) + b * H (push f q) ≤ H (push f (a • p + b • q)) := by
  simp only [push_linear, H_eq, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply]
  apply sum_le_sum
  intro z _
  exact Real.concaveOn_negMulLog.2 (push_nonneg f hp z) (push_nonneg f hq z) ha hb hab

private abbrev PairSpace (X Y : Type) := (X → ℝ) × (Y → ℝ) × ℝ

private def region (f : X × Y → Z) : Set (PairSpace X Y) :=
  {t | ∃ r : X × Y → ℝ, Law r ∧ push Prod.fst r = t.1 ∧ push Prod.snd r = t.2.1 ∧
    t.2.2 ≤ H (push f r)}

private theorem region_convex (f : X × Y → Z) : Convex ℝ (region f) := by
  rintro x ⟨r, hr, hx, hy, hz⟩ y ⟨s, hs, hx', hy', hz'⟩ a b ha hb hab
  refine ⟨a • r + b • s, law_mix _ _ hr hs ha hb hab, ?_, ?_, ?_⟩
  · rw [push_linear, hx, hx']
    rfl
  · rw [push_linear, hy, hy']
    rfl
  · exact (add_le_add (mul_le_mul_of_nonneg_left hz ha)
      (mul_le_mul_of_nonneg_left hz' hb)).trans (H_mix f r s hr hs ha hb hab)

/-- The unbounded hypograph is closed by projecting away the compact simplex. -/
private theorem region_closed (f : X × Y → Z) : IsClosed (region f) := by
  let S := {r : X × Y → ℝ | Law r}
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (law_compact (X × Y))
  let T : Set (PairSpace X Y × S) := {z |
    push Prod.fst z.2.val = z.1.1 ∧ push Prod.snd z.2.val = z.1.2.1 ∧
    z.1.2.2 ≤ H (push f z.2.val)}
  have eq : region f = Prod.fst '' T := by
    ext t
    constructor
    · rintro ⟨r,hr,hx,hy,hz⟩
      exact ⟨(t, ⟨r,hr⟩), ⟨hx,hy,hz⟩, rfl⟩
    · rintro ⟨⟨v,r⟩,hv,rfl⟩
      exact ⟨r.val,r.property,hv⟩
  rw [eq]
  apply isClosedMap_fst_of_compactSpace
  have c : Continuous (fun z : PairSpace X Y × S => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact (isClosed_eq ((push_continuous Prod.fst).comp c) continuous_fst.fst).inter
    ((isClosed_eq ((push_continuous Prod.snd).comp c) continuous_fst.snd.fst).inter
    (isClosed_le continuous_fst.snd.snd ((H_continuous Z).comp ((push_continuous f).comp c))))

private theorem product_law (p : X → ℝ) (q : Y → ℝ) (hp : Law p) (hq : Law q) :
    ∃ r : X × Y → ℝ, Law r ∧ push Prod.fst r = p ∧ push Prod.snd r = q := by
  refine ⟨(fun a => p a.1 * q a.2),
    ⟨fun a => mul_nonneg (hp.1 _) (hq.1 _), ?_⟩, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum, hq.2, mul_one, hp.2]
  · funext x
    simp only [push, Fintype.sum_prod_type_right, Fintype.sum_ite_eq', ← mul_sum, hq.2,
      mul_one]
  · funext y
    simp only [push, Fintype.sum_prod_type, Fintype.sum_ite_eq', ← sum_mul, hp.2, one_mul]

omit [DecidableEq X] in
private theorem expectation_push (f : X → Z) (p : X → ℝ) (u : Z → ℝ) :
    ∑ z, push f p z * u z = ∑ x, p x * u (f x) := by
  unfold push
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => Fintype.sum_ite_eq _ _

private theorem dual_expansion (l : StrongDual ℝ (PairSpace X Y)) :
    ∃ (u : X → ℝ) (v : Y → ℝ) (c : ℝ), ∀ (p : X → ℝ) (q : Y → ℝ) (t : ℝ),
      l (p, q, t) = (∑ x, p x * u x) + (∑ y, q y * v y) + t * c := by
  let e : X → PairSpace X Y := fun x => (Pi.single x 1, 0, 0)
  let d : Y → PairSpace X Y := fun y => (0, Pi.single y 1, 0)
  let b : PairSpace X Y := (0, 0, 1)
  refine ⟨fun x => l (e x), fun y => l (d y), l b, ?_⟩
  intro p q t
  have decomp : (p,q,t) = (∑ x, p x • e x) + (∑ y, q y • d y) + t • b := by
    ext i <;> simp [e, d, b, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  rw [decomp]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]

omit [DecidableEq X] in
private theorem dual_scale (u : X → ℝ) (p : X → ℝ) {c : ℝ} (hc : 0 < c) :
    c * (∑ x, p x * (u x / c)) = ∑ x, p x * u x := by
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_left_comm, mul_div_cancel₀ _ hc.ne']

/-- Dual potential inequalities force a coupling with the target marginals
and at least the desired entropy after applying the map f. -/
theorem entropy_separation (f : X × Y → Z) (p : X → ℝ) (q : Y → ℝ) (C : ℝ)
    (hp : Law p) (hq : Law q)
    (dual : ∀ (u : X → ℝ) (v : Y → ℝ), ∃ r : X × Y → ℝ, Law r ∧
      (∑ x, p x * u x) + (∑ y, q y * v y) + C ≤
      (∑ a, r a * (u a.1 + v a.2)) + H (push f r)) :
    ∃ r : X × Y → ℝ, Law r ∧ push Prod.fst r = p ∧ push Prod.snd r = q ∧
      C ≤ H (push f r) := by
  by_contra h
  have hm : (p,q,C) ∉ region f := h
  obtain ⟨l,t,hl,ht⟩ := geometric_hahn_banach_closed_point
    (region_convex f) (region_closed f) hm
  obtain ⟨u,v,c,hrep⟩ := dual_expansion l
  have strict (r : X × Y → ℝ) (hr : Law r) :
      (∑ x, push Prod.fst r x * u x) + (∑ y, push Prod.snd r y * v y) +
          H (push f r) * c < (∑ x, p x * u x) + (∑ y, q y * v y) + C * c := by
    rw [← hrep, ← hrep]
    exact (hl _ ⟨r,hr,rfl,rfl,le_rfl⟩).trans ht
  have hc : 0 < c := by
    obtain ⟨r,hr,hx,hy⟩ := product_law p q hp hq
    have h₁ := strict r hr
    rw [hx,hy,add_lt_add_iff_left] at h₁
    have h₂ : H (push f r) < C := lt_of_not_ge (fun he => h ⟨r,hr,hx,hy,he⟩)
    exact lt_of_not_ge (fun he => h₁.not_ge (mul_le_mul_of_nonpos_right h₂.le he))
  obtain ⟨r,hr,hbound⟩ := dual (fun x => u x / c) (fun y => v y / c)
  simp only [mul_add, sum_add_distrib] at hbound
  rw [← expectation_push Prod.fst r (fun x => u x / c),
      ← expectation_push Prod.snd r (fun y => v y / c)] at hbound
  have done := mul_le_mul_of_nonneg_left hbound hc.le
  simp only [mul_add, dual_scale _ _ hc, mul_comm c C, mul_comm c (H (push f r))] at done
  exact (strict r hr).not_ge done

end Sharp.FB

#print axioms Sharp.FB.entropy_separation

