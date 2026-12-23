module
public import Dense50.Base
public import Mathlib.Algebra.BigOperators.Field
/-! Independent sums and posteriors are computed point by point so that
the later conditioning identities also apply on zero-mass fibres. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

namespace Point

/-- Condition a nonnegative table on a finite label, with a fixed
default for zero-mass events. -/
def normalized {E : Type} [Fintype E] (d : Point E) (p : E → ℝ)
    (hp : ∀ x, 0 ≤ p x) : Point E := by
  classical
  by_cases h : ∑ x, p x = 0
  · exact d
  · exact ⟨fun x => p x / ∑ y, p y, fun x => div_nonneg (hp x) (sum_nonneg fun i _ => hp i),
      by rw [← sum_div, div_self h]⟩

lemma normalize_mass {E : Type} [Fintype E] (d : Point E) (p : E → ℝ)
    (hp : ∀ x, 0 ≤ p x) (x : E) :
    (∑ y, p y) * (normalized d p hp).p x = p x := by
  unfold normalized
  split
  next h =>
    have a : p x ≤ ∑ y, p y := single_le_sum (f := p) (fun i _ => hp i) (mem_univ x)
    rw [h,zero_mul]
    exact (hp x).antisymm (a.trans_eq h)
  next h => exact mul_div_cancel₀ _ h


def plus (p q : Point G) : Point G :=
  (p.pair q).image (fun z => z.1+z.2)

lemma plus_formula (p q : Point G) (t : G) :
    (p.plus q).p t = ∑ x, p.p x * q.p (x+t) := by
  have hv (x y : G) : x+y=t ↔ y=x+t := by
    constructor
    · intro h
      rw [← h,flip_twice]
    · intro h
      rw [h,flip_twice]
  simp only [plus,pair,image,push,independent,Fintype.sum_prod_type,hv,Fintype.sum_ite_eq']

def side (p q : Point G) (t : G) : Point G :=
  normalized p (fun x => p.p x * q.p (x+t))
    (fun x => mul_nonneg (p.law.1 x) (q.law.1 (x+t)))

lemma side_weight (p q : Point G) (t x : G) :
    (p.plus q).p t * (p.side q t).p x = p.p x * q.p (x+t) := by
  rw [plus_formula]
  exact normalize_mass p (fun a => p.p a * q.p (a+t)) _ x

def sides (p q : Point G) : LawFam G := (p.plus q).label (p.side q)

omit [DecidableEq G] in
lemma sum_flip (f : G → ℝ) (z : G) :
    ∑ x, f (z+x) = ∑ x, f x := by
  exact Fintype.sum_bijective (fun x => z+x) (Function.Involutive.bijective (flip_twice z))
    _ _ (fun _ => rfl)

lemma plus_comm (p q : Point G) : p.plus q = q.plus p := by
  ext t
  rw [plus_formula, plus_formula, ← sum_flip (fun x => q.p x * p.p (x+t)) t]
  refine sum_congr rfl fun i _ => ?_
  rw [add_comm t i,add_assoc,twice_zero,add_zero,mul_comm]

lemma plus_assoc (p q r : Point G) : (p.plus q).plus r = p.plus (q.plus r) := by
  ext t
  simp only [plus_formula, sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_flip (fun x => p.p i * (q.p x * r.p (x+(i+t)))) i]
  refine sum_congr rfl fun j _ => ?_
  have k : i+j+(i+t) = j+t := by
    rw [add_assoc,add_left_comm j,← add_assoc,twice_zero,zero_add]
  rw [k, mul_assoc]

omit [Module (ZMod 2) G] in
lemma ent_plus (p q : Point G) : p.ent ≤ (p.plus q).ent := by
  exact H_independent_ge_left p.law q.law (fun z => z.1 + z.2)
    fun _ _ _ => add_right_cancel

lemma entropy_sides (p q : Point G) :
    (p.sides q).avg ent = p.ent + q.ent - (p.plus q).ent := by
  have je := H_joint (p.plus q).p (fun t => (p.side q t).law)
  have h : joint (p.plus q).p (fun t => (p.side q t).p) =
      push (fun z : G × G => (z.1+z.2,z.1)) (independent p.p q.p) := by
    funext z
    obtain ⟨t,x⟩ := z
    have hv (a b : G) : (a+b=t ∧ a=x) ↔ a=x ∧ b=x+t := by
      constructor
      · rintro ⟨h,j⟩
        subst a
        rw [← h, flip_twice]; simp
      · rintro ⟨h,j⟩
        rw [h,j,flip_twice]; simp
    simp only [joint, side_weight,push,Fintype.sum_prod_type,Prod.mk.injEq,hv,
      independent]
    simp [ite_and]
  rw [h,H_push_inj _ (by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change (a+b,a) = (c+d,c) at h
    rw [Prod.mk.injEq] at h
    obtain ⟨he,rfl⟩ := h
    rw [add_left_cancel he]),H_independent _ _ p.law q.law] at je
  unfold sides ent
  rw [avg_label]
  linarith
