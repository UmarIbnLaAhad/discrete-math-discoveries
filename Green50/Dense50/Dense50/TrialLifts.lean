module
public import Dense50.Batch
public import Dense50.Trial

/-! Conditional two-trial estimates for three and four labelled draws. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Sharp.FB Finset
open scoped Classical
namespace Dense50
open Family

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

/-- Draw each label once. Given those two labels, double the resulting
convolution using two independent copies with those very same labels. -/
def sameLoss (S : Flat G) (P Q : LawFam G) :=
  (addLaw P Q).avg fun k => loss S (k.plus k)

private lemma push_shift (p : Point G) (t k : G) :
    push (fun x => x+t) p.p k = p.p (k+t) := by
  have ht (x : G) : x+t=k ↔ x=k+t := by
    constructor
    · intro hx
      rw [← hx,add_assoc,twice_zero,add_zero]
    · intro hx
      rw [hx,add_assoc,twice_zero,add_zero]
  simp only [push,ht,Fintype.sum_ite_eq']

private lemma trial_loss (S : Flat G) (w : Point G) (Y : G → Point G) (u v : Point G)
    (hu : mixture w.p (fun t => (Y t).p) = u.p)
    (hv : mixture w.p (fun t => push (fun x => x+t) (Y t).p) = v.p) :
    2*loss S u + 2*loss S v ≤
      loss S w + ∑ t, w.p t * (2*loss S (Y t) + loss S ((Y t).plus (Y t))) := by
  have a := trial w.p (fun t => (Y t).p) w.law (fun t => (Y t).law)
  rw [hu,hv] at a
  change (∑ t, w.p t * ((Y t).plus (Y t)).ent) +
    2 * (w.ent + ∑ t, w.p t * (Y t).ent) ≤ w.ent + 2 * u.ent + 2 * v.ent at a
  have z : ∑ t, w.p t * (2*loss S (Y t) + loss S ((Y t).plus (Y t))) =
      3 * cap S - 2 * (∑ t, w.p t * (Y t).ent) -
        (∑ t, w.p t * ((Y t).plus (Y t)).ent) := by
    have m : 3 * cap S = ∑ t, w.p t * (3 * cap S) := by rw [← sum_mul,w.law.2,one_mul]
    rw [m,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by unfold loss; ring
  rw [z]
  unfold loss
  linarith only [a]

private lemma trial3_left (p q r : Point G) :
    mixture (q.plus r).p (fun t => (p.plus (q.side r t)).p) = (p.plus q).p := by
  funext k
  simp only [mixture,Point.plus_formula p,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_left_comm ((q.plus r).p _) (p.p x), Point.side_weight]
  rw [← mul_sum,← mul_sum,Point.sum_flip r.p,r.law.2,mul_one]

private lemma trial3_right (p q r : Point G) :
    mixture (q.plus r).p (fun t => push (fun x => x+t) (p.plus (q.side r t)).p) =
      (p.plus r).p := by
  funext k
  simp only [mixture,push_shift,Point.plus_formula p,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_left_comm ((q.plus r).p _) (p.p x), Point.side_weight]
  have e (t : G) : x+k+t+t=x+k := by rw [add_assoc,twice_zero,add_zero]
  simp only [e,← add_assoc x k,← mul_sum,← sum_mul,Point.sum_flip q.p,q.law.2,one_mul]

private lemma trial3_point (S : Flat G) (p q r : Point G) :
    2*loss S (p.plus q) + 2*loss S (p.plus r) ≤
      loss S (q.plus r) + (q.sides r).avg
        (fun u => 2*loss S (p.plus u) + loss S ((p.plus u).plus (p.plus u))) :=
  trial_loss S (q.plus r) (fun t => p.plus (q.side r t))
    (p.plus q) (p.plus r) (trial3_left _ _ _) (trial3_right _ _ _)

theorem trial3 (S : Flat G) (P Q : LawFam G) :
    h S (addLaw Q Q) ≤
      2*(h S (addLaw Q Q)+h S (addLaw P (meet Q Q))-2*h S (addLaw P Q)) +
      sameLoss S P (meet Q Q) := by
  let lhs (p q r : Point G) := 2*loss S (p.plus q) + 2*loss S (p.plus r)
  let rhs (p q r : Point G) := loss S (q.plus r) + (q.sides r).avg
      (fun u => 2*loss S (p.plus u) + loss S ((p.plus u).plus (p.plus u)))
  have est :
      (P.avg fun p => Q.avg fun q => Q.avg (lhs p q)) ≤
        (P.avg fun p => Q.avg fun q => Q.avg (rhs p q)) :=
    P.avg_le fun i _ => Q.avg_le fun j _ => Q.avg_le fun k _ => trial3_point _ _ _ _
  simp only [lhs,rhs,avg_add,avg_mul,avg_const] at est
  simp only [h,sameLoss,addLaw,meet,avg_bind,avg_map]
  linarith only [est]

#print axioms trial3

private lemma cross_shuffle (p q r s : Point G) :
    (p.plus q).plus (r.plus s) = (p.plus r).plus (q.plus s) := by
  rw [Point.plus_assoc, Point.plus_assoc p r, ← Point.plus_assoc q, ← Point.plus_assoc r,
    Point.plus_comm q r]

private lemma trial4_cell (p q r s : Point G) (t u k : G) :
    ((p.plus q).plus (r.plus s)).p t *
       (((p.plus q).side (r.plus s) t).p u *
          ((p.side q u).plus (r.side s (u+t))).p k) =
    ∑ x, (p.p x*r.p (x+k)) * (q.p (x+u)*s.p ((x+u)+(k+t))) := by
  rw [← mul_assoc,Point.side_weight,Point.plus_formula (p.side q u),mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_mul_mul_comm,Point.side_weight,Point.side_weight,
    add_add_add_comm x k u t,mul_mul_mul_comm]

private lemma trial4_left (p q r s : Point G) (t : G)
    (ht : 0 < ((p.plus q).plus (r.plus s)).p t) :
    mixture ((p.plus q).side (r.plus s) t).p
        (fun u => ((p.side q u).plus (r.side s (u+t))).p) =
      ((p.plus r).side (q.plus s) t).p := by
  funext k
  apply mul_left_cancel₀ ht.ne'
  conv_rhs => rw [cross_shuffle,Point.side_weight,Point.plus_formula,sum_mul]
  simp only [mixture, mul_sum,trial4_cell]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum,Point.plus_formula q s,
    ← Point.sum_flip (fun y => q.p y * s.p (y+(k+t))) x]

private lemma trial4_right (p q r s : Point G) (t : G)
    (ht : 0 < ((p.plus q).plus (r.plus s)).p t) :
    mixture ((p.plus q).side (r.plus s) t).p
        (fun u => push (fun x => x+u) ((p.side q u).plus (r.side s (u+t))).p) =
      ((q.plus r).side (p.plus s) t).p := by
  funext k
  apply mul_left_cancel₀ ht.ne'
  conv_rhs =>
    rw [Point.plus_comm p q,cross_shuffle,Point.side_weight,
        mul_comm,Point.plus_formula,sum_mul]
  simp only [mixture,push_shift,mul_sum,trial4_cell]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Point.plus_formula q r,
    ← Point.sum_flip (fun y => q.p y * r.p (y+k)) x,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have a : x+(k+u)=x+u+k := by rw [add_comm k u,add_assoc]
  have b : x+u+(k+u+t)=x+(k+t) := by
    rw [add_right_comm k u t,add_comm (k+t) u,add_assoc,flip_twice]
  rw [a,b]
  ring

private lemma trial4_swap (a b : Point G) (f : G → G → ℝ) :
    (∑ t, (a.plus b).p t * ∑ u, (a.side b t).p u * f u (u+t)) =
      ∑ u, a.p u * ∑ v, b.p v * f u v := by
  simp only [mul_sum,← mul_assoc,Point.side_weight]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  exact Point.sum_flip (fun v => a.p u * b.p v * f u v) u

private def doubleCost (S : Flat G) (k : Point G) : ℝ :=
  2*loss S k + loss S (k.plus k)

private lemma trial4_point (S : Flat G) (p q r s : Point G) :
    2*((p.plus r).sides (q.plus s)).avg (loss S) +
      2*((q.plus r).sides (p.plus s)).avg (loss S) ≤
    ((p.plus q).sides (r.plus s)).avg (loss S) +
      (p.sides q).avg (fun a => (r.sides s).avg (fun b => doubleCost S (a.plus b))) := by
  let K (u v : G) := (p.side q u).plus (r.side s v)
  let T := (p.plus q).plus (r.plus s)
  let W := (p.plus q).side (r.plus s)
  have ht₁ : (p.plus r).plus (q.plus s) = T := (cross_shuffle _ _ _ _).symm
  have ht₂ : (q.plus r).plus (p.plus s) = T := by
    rw [← cross_shuffle,Point.plus_comm q p]
  simp only [Point.sides,Point.avg_label,ht₁,ht₂]
  rw [← trial4_swap (p.plus q) (r.plus s)
        (fun u v => doubleCost S ((p.side q u).plus (r.side s v)))]
  change 2 * (∑ t, T.p t * loss S ((p.plus r).side (q.plus s) t)) +
      2 * (∑ t, T.p t * loss S ((q.plus r).side (p.plus s) t)) ≤
    (∑ t, T.p t * loss S (W t)) +
      ∑ t, T.p t * ∑ u, (W t).p u * doubleCost S (K u (u+t))
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  rcases (T.law.1 t).eq_or_lt with ht|ht
  · rw [← ht]
    simp
  rw [mul_left_comm (2:ℝ) (T.p t),mul_left_comm (2:ℝ) (T.p t), ← mul_add (T.p t), ← mul_add (T.p t)]
  apply mul_le_mul_of_nonneg_left _ ht.le
  exact trial_loss S (W t) (fun u => K u (u+t))
    ((p.plus r).side (q.plus s) t) ((q.plus r).side (p.plus s) t)
    (trial4_left p q r s t ht) (trial4_right p q r s t ht)

/-- A scalar four-variable inequality can be averaged before instantiating
the law-valued quantities. This keeps the permutations purely formal. -/
private lemma four_avg {X : Type} (P : Family X) (c d : X → X → X → X → ℝ)
    (k : ∀ p q r s, 2*c p r q s + 2*c q r p s ≤ c p q r s + d p q r s) :
     3*(P.avg fun p => P.avg fun q => P.avg fun r => P.avg fun s => c p q r s) ≤
     (P.avg fun p => P.avg fun q => P.avg fun r => P.avg fun s => d p q r s) := by
  have e : (P.avg fun p => P.avg fun q => P.avg fun r => P.avg fun s =>
      2*c p r q s + 2*c q r p s) ≤
      (P.avg fun p => P.avg fun q => P.avg fun r => P.avg fun s =>
      c p q r s + d p q r s) :=
    P.avg_le fun _ _ => P.avg_le fun _ _ => P.avg_le fun _ _ =>
      P.avg_le fun _ _ => k _ _ _ _
  simp only [avg_add,avg_mul] at e
  have h₁ :
      (P.avg fun p => P.avg fun q => P.avg fun r => P.avg fun s => c p r q s) =
      (P.avg fun p => P.avg fun q => P.avg fun r => P.avg fun s => c p q r s) :=
    P.avg_congr fun i _ => exchange P P (fun q r => P.avg (c (P.val i) r q))
  have h₂ :
      (P.avg fun p => P.avg fun q => P.avg fun r => P.avg fun s => c q r p s) =
      (P.avg fun p => P.avg fun q => P.avg fun r => P.avg fun s => c p q r s) := by
    rw [exchange P P (fun p q => P.avg fun r => P.avg fun s => c q r p s)]
    exact h₁
  rw [h₁,h₂] at e
  linarith only [e]

omit [Module (ZMod 2) G] in
private lemma add_avg4 (P Q : LawFam G) (f : Point G → ℝ) :
    (addLaw P Q).avg f = P.avg (fun p => Q.avg (fun q => f (p.plus q))) := by
  simp only [addLaw,avg_bind,avg_map]

omit [Module (ZMod 2) G] in
private lemma meet_avg4 (P Q : LawFam G) (f : Point G → ℝ) :
    (meet P Q).avg f = P.avg (fun p => Q.avg (fun q => (p.sides q).avg f)) := by
  simp only [meet,avg_bind]

omit [Module (ZMod 2) G] in
private lemma four_expand (P : LawFam G) (f : Point G → ℝ) :
    (P.avg fun p => P.avg fun q => P.avg fun r => P.avg fun s =>
      (p.sides q).avg fun a => (r.sides s).avg fun b => f (a.plus b)) =
      (addLaw (meet P P) (meet P P)).avg f := by
  rw [add_avg4,meet_avg4]
  apply P.avg_congr
  intro i _
  apply P.avg_congr
  intro j _
  let R := (P.val i).sides (P.val j)
  simp only [meet_avg4]
  rw [exchange R P (fun a r =>
     P.avg fun s => (r.sides s).avg fun b => f (a.plus b))]
  exact P.avg_congr fun k _ => exchange P R
     (fun s a => ((P.val k).sides s).avg fun b => f (a.plus b))

omit [Module (ZMod 2) G] in
private lemma four_contract (P : LawFam G) (f : Point G → ℝ) :
    (P.avg fun p => P.avg fun q => P.avg fun r => P.avg fun s =>
      ((p.plus q).sides (r.plus s)).avg f) =
      (meet (addLaw P P) (addLaw P P)).avg f := by
  rw [meet_avg4,add_avg4]
  exact P.avg_congr fun i _ => P.avg_congr fun j _ =>
    (add_avg4 P P (fun z => (((P.val i).plus (P.val j)).sides z).avg f)).symm

private lemma four_cost (S : Flat G) (P Q : LawFam G) :
    (addLaw P Q).avg (doubleCost S) = 2*h S (addLaw P Q) + sameLoss S P Q := by
  unfold doubleCost h sameLoss
  rw [avg_add,avg_mul]

/-- Four independently labelled draws. -/
theorem trial4_meet (S : Flat G) (P : LawFam G) :
    3*h S (meet (addLaw P P) (addLaw P P)) ≤
      2*h S (addLaw (meet P P) (meet P P)) + sameLoss S (meet P P) (meet P P) := by
  have e := four_avg P
    (fun p q r s => ((p.plus q).sides (r.plus s)).avg (loss S))
    (fun p q r s => (p.sides q).avg fun a =>
      (r.sides s).avg fun b => doubleCost S (a.plus b))
    (trial4_point S)
  rw [four_expand P (doubleCost S),four_contract P (loss S),four_cost] at e
  exact e

theorem trial4 (S : Flat G) (P : LawFam G) :
    3*(2*h S (addLaw P P) - h S (addLaw (addLaw P P) (addLaw P P))) ≤
      2*h S (addLaw (meet P P) (meet P P)) + sameLoss S (meet P P) (meet P P) := by
  have e := trial4_meet S P
  rwa [ent_meet, ← two_mul] at e

#print axioms trial4
end Dense50
