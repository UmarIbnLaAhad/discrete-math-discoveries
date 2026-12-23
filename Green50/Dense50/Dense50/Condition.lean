module
public import Dense50.Operations
/-! Associativity for independent conditional laws when their first
representative is retained. There is no choice of coordinates for L. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family

omit [AddCommGroup G] [DecidableEq G] [Module (ZMod 2) G] in
lemma avg_eq_weight {p q : Point G} {a b : ℝ} (F : Point G → ℝ)
    (h : ∀ x, a * p.p x = b * q.p x) : a*F p = b*F q := by
  have e := sum_congr (show @univ G _ = univ from rfl) (fun i _ => h i)
  rw [← mul_sum, ← mul_sum,p.law.2,q.law.2,mul_one,mul_one] at e
  subst b
  by_cases c : a = 0
  · simp [c]
  have v : p=q := Point.ext (fun x => mul_left_cancel₀ c (h x))
  rw [v]

namespace Point

lemma assoc_one (p q r : Point G) (f : Point G → ℝ) (u v : G) :
    (p.plus q).p u * (((p.side q u).plus r).p (u+v) * f ((p.side q u).side r (u+v))) =
    (q.plus r).p v * ((p.plus (q.side r v)).p u * f (p.side (q.side r v) u)) := by
  rw [← mul_assoc, ← mul_assoc]
  apply avg_eq_weight
  intro x
  rw [mul_assoc,side_weight,← mul_assoc,side_weight,mul_assoc _ _ ((p.side _ _).p x),
      side_weight, mul_left_comm ((q.plus r).p v), side_weight,add_assoc,mul_assoc]

lemma assoc_sides (p q r : Point G) (f : Point G → ℝ) :
    ((p.sides q).avg fun k => (k.sides r).avg f) =
    ((q.sides r).avg fun l => (p.sides l).avg f) := by
  simp only [sides,avg_label,mul_sum]
  rw [sum_comm (f := fun (v u : G) => (q.plus r).p v * ((p.plus (q.side r v)).p u *
    f (p.side (q.side r v) u)))]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_flip (fun a => (p.plus q).p u *
    (((p.side q u).plus r).p a * f ((p.side q u).side r a))) u]
  exact sum_congr rfl fun v _ => assoc_one p q r f u v

end Point

lemma meet_assoc (P Q R : LawFam G) (f : Point G → ℝ) :
    (meet (meet P Q) R).avg f = (meet P (meet Q R)).avg f := by
  simp only [meet,avg_bind]
  refine congrArg P.avg (funext fun p => congrArg Q.avg (funext fun q => ?_))
  rw [exchange (p.sides q) R]
  exact congrArg R.avg (funext fun r => p.assoc_sides q r f)

namespace Point


lemma cut_one (p q : Point G) (T : Flat G) (f : Point G → ℝ)
    (x y : G ⧸ T) (t : G) :
    (p.proj T).p x * ((q.proj T).p y * (((p.atClass T x).plus (q.atClass T y)).p t *
      f ((p.atClass T x).side (q.atClass T y) t))) =
    if x + T.mkQ t = y then (p.plus q).p t * (((p.side q t).proj T).p x *
      f ((p.side q t).atClass T x)) else 0 := by
  rw [← mul_assoc,← mul_assoc]
  let a := (p.plus q).p t * ((p.side q t).proj T).p x
  have e : (if x + T.mkQ t = y then (p.plus q).p t * (((p.side q t).proj T).p x *
      f ((p.side q t).atClass T x)) else 0) =
      (if x + T.mkQ t = y then a else 0) * f ((p.side q t).atClass T x) := by
    unfold a
    split <;> simp [mul_assoc]
  rw [e]
  apply avg_eq_weight
  intro i
  rw [mul_assoc,side_weight,mul_mul_mul_comm,class_weight,class_weight]
  unfold a
  conv_rhs => rw [ite_mul,zero_mul,mul_assoc,class_weight,mul_ite,mul_zero,side_weight]
  change (if T.mkQ i=x then p.p i else 0)*(if T.mkQ (i+t)=y then q.p (i+t) else 0) = _
  rw [map_add]
  by_cases hi : T.mkQ i=x
  · simp [hi,show (Submodule.Quotient.mk i : G ⧸ T)=x from hi, mul_ite]
  · simp [show (Submodule.Quotient.mk i : G ⧸ T)≠x from hi]

lemma cut_sides (p q : Point G) (T : Flat G) (f : Point G → ℝ) :
    ((p.fibers T).avg fun p' => (q.fibers T).avg fun q' => (p'.sides q').avg f) =
    ((p.sides q).avg fun k => (k.fibers T).avg f) := by
  simp only [sides,fibers,avg_label,mul_sum,cut_one]
  rw [sum_comm (f := fun (t : G) (c : G ⧸ T) => (p.plus q).p t *
    (((p.side q t).proj T).p c * f ((p.side q t).atClass T c)))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  exact Fintype.sum_ite_eq _ (fun _ => _)

end Point

lemma cut_meet (P Q : LawFam G) (T : Flat G) (f : Point G → ℝ) :
    (meet (cut P T) (cut Q T)).avg f = (cut (meet P Q) T).avg f := by
  simp only [meet,cut,avg_bind]
  refine congrArg P.avg (funext fun p => ?_)
  rw [exchange (p.fibers T) Q]
  exact congrArg Q.avg (funext fun q => p.cut_sides q T f)
