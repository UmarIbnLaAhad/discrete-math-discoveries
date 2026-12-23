module
public import Support50.Index
public import Mathlib.Analysis.Real.Sqrt
/-! One-coordinate selection at the golden-ratio threshold.
With x members using a coordinate and y missing it, choose the
largest x/y among the three downsets. If y ≤ H x, we can cover that
coordinate retaining at least 1/8 of the size product. Otherwise
leaving it uncovered retains at least H/8. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section

open Finset
namespace Support50

def φ : ℝ := (1 + Real.sqrt 5)/2
def H : ℝ := 2 + Real.sqrt 5

lemma φ_gt_one : 1 < φ := by
  unfold φ
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]

lemma H_gt_four : 4 < H := by
  unfold H
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]

lemma H_pos : 0 < H := by linarith only [H_gt_four]
lemma H_one : 1 ≤ H := by linarith only [H_gt_four]

lemma H_sq : H^2 = 4*H+1 := by
  unfold H
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

lemma H_eq : H = φ^3 := by
  unfold H φ
  have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  linarith only [a, congrArg (fun x : ℝ => x * Real.sqrt 5) a]

lemma H_cube : (1+H)^3 = 8*H^2 := by
  linarith only [H_sq, congrArg (fun x : ℝ => H*x) H_sq]

lemma ratio_real {x y : ℝ} (p : 0 ≤ x) (a : x ≤ y) (b : y ≤ H*x) :
    (x+y)^3 ≤ 8*x*y^2 := by
  have h : 0 ≤ 4*x*y+x^2-y^2 := by
    have k : 0 ≤ y+(H-4)*x := add_nonneg (p.trans a)
      (mul_nonneg (sub_nonneg.mpr H_gt_four.le) p)
    have j := mul_nonneg (sub_nonneg.mpr b) k
    linarith only [j,congrArg (fun z : ℝ => z*x^2) H_sq]
  linarith only [mul_nonneg (sub_nonneg.mpr a) h]

lemma ratio_bound {x y : ℕ} (a : x ≤ y) (b : (y:ℝ) ≤ H*x) :
    (x+y)^3 ≤ 8*x*y^2 := by
  have c : (x:ℝ) ≤ y := by exact_mod_cast a
  exact_mod_cast ratio_real (Nat.cast_nonneg _) c b

lemma chose {x y u v g h : ℕ} (pos : 0 < y)
    (a : x ≤ y) (b : (y:ℝ) ≤ H*x)
    (c : u*y ≤ x*v) (d : g*y ≤ x*h) :
    (x+y)*(u+v)*(g+h) ≤ 8*(x*v*h) := by
  have t := ratio_bound a b
  have e : (u+v)*y ≤ (x+y)*v := by linarith
  have f : (g+h)*y ≤ (x+y)*h := by linarith
  apply Nat.le_of_mul_le_mul_right _ (show 0 < y^2 by positivity)
  calc
    _ = (x+y)*(((u+v)*y)*((g+h)*y)) := by ring
    _ ≤ (x+y)*(((x+y)*v)*((x+y)*h)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul e f)
    _ = (x+y)^3*(v*h) := by ring
    _ ≤ (8*x*y^2)*(v*h) := Nat.mul_le_mul_right _ t
    _ = _ := by ring

lemma skipped {x y u v g h : ℕ}
    (a : H*(x:ℝ) ≤ y) (b : H*(u:ℝ) ≤ v) (c : H*(g:ℝ) ≤ h) :
    H * (((x+y)*(u+v)*(g+h):ℕ):ℝ) ≤ 8 * ((y*v*h:ℕ):ℝ) := by
  push_cast
  have i : H*((x:ℝ)+y) ≤ (1+H)*y := by linarith only [a]
  have j : H*((u:ℝ)+v) ≤ (1+H)*v := by linarith only [b]
  have k : H*((g:ℝ)+h) ≤ (1+H)*h := by linarith only [c]
  have hp := H_pos
  have e := mul_le_mul (mul_le_mul i j (by positivity) (by positivity))
    k (by positivity) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < H^2 by positivity)
  linarith only [e, congrArg (fun z : ℝ => z * (y:ℝ) * v * h) H_cube]

private lemma trans_pair {x y u v g h : ℕ} (b : 0 < v)
    (p : u*y ≤ x*v) (q : g*v ≤ u*h) : g*y ≤ x*h := by
  apply Nat.le_of_mul_le_mul_right _ b
  linarith only [Nat.mul_le_mul_right h p, Nat.mul_le_mul_right y q]

lemma largest_pair {x y u v g h : ℕ} (p : 0<y) (q : 0<v) (_r : 0<h) :
    (u*y ≤ x*v ∧ g*y ≤ x*h) ∨ (x*v ≤ u*y ∧ g*v ≤ u*h) ∨
    (x*h ≤ g*y ∧ u*h ≤ g*v) := by
  rcases le_total (u*y) (x*v) with a | a
  · rcases le_total (g*y) (x*h) with b | b
    · exact .inl ⟨a,b⟩
    · exact .inr (.inr ⟨b,trans_pair p b a⟩)
  · rcases le_total (g*v) (u*h) with b | b
    · exact .inr (.inl ⟨a,b⟩)
    · exact .inr (.inr ⟨trans_pair q b a,b⟩)

lemma selected_or_skipped {x y u v g h : ℕ} (p : 0<y)
    (a : x ≤ y) (c : u*y ≤ x*v) (d : g*y ≤ x*h) :
    (x+y)*(u+v)*(g+h) ≤ 8*(x*v*h) ∨
    H * (((x+y)*(u+v)*(g+h):ℕ):ℝ) ≤ 8 * ((y*v*h:ℕ):ℝ) := by
  rcases le_total (y:ℝ) (H*x) with b | b
  · exact Or.inl (chose p a b c d)
  · right
    have py : 0 < (y:ℝ) := by exact_mod_cast p
    have j : H*(u:ℝ) ≤ v := by
      apply le_of_mul_le_mul_right _ py
      have i : (u:ℝ)*y ≤ x*(v:ℝ) := by exact_mod_cast c
      linarith only [mul_le_mul_of_nonneg_left i H_pos.le,
        mul_le_mul_of_nonneg_right b (Nat.cast_nonneg v : (0:ℝ) ≤ v)]
    have k : H*(g:ℝ) ≤ h := by
      apply le_of_mul_le_mul_right _ py
      have i : (g:ℝ)*y ≤ x*(h:ℝ) := by exact_mod_cast d
      linarith only [mul_le_mul_of_nonneg_left i H_pos.le,
        mul_le_mul_of_nonneg_right b (Nat.cast_nonneg h : (0:ℝ) ≤ h)]
    exact skipped b j k

lemma split_three {x y u v g h : ℕ} (p : 0<y) (q : 0<v) (r : 0<h)
    (a : x ≤ y) (b : u ≤ v) (c : g ≤ h) :
    H * (((x+y)*(u+v)*(g+h):ℕ):ℝ) ≤ 8 * ((y*v*h:ℕ):ℝ) ∨ (x+y)*(u+v)*(g+h) ≤ 8*(x*v*h) ∨
    (x+y)*(u+v)*(g+h) ≤ 8*(y*u*h) ∨ (x+y)*(u+v)*(g+h) ≤ 8*(y*v*g) := by
  rcases largest_pair (x:=x) (u:=u) (g:=g) p q r with w|w|w
  · rcases selected_or_skipped p a w.1 w.2 with e|e
    · exact .inr (.inl e)
    · exact .inl e
  · rcases selected_or_skipped q b w.1 w.2 with e|e
    · exact .inr (.inr (.inl (by linarith only [e])))
    · exact .inl (by push_cast at e ⊢; linarith only [e])
  · rcases selected_or_skipped r c w.1 w.2 with e|e
    · exact .inr (.inr (.inr (by linarith only [e])))
    · exact .inl (by push_cast at e ⊢; linarith only [e])
