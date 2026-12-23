module
public import Cubic.ZeroSpace
public import Quad.System

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Quad Finset Module

namespace Cubic
variable {V : Type} [AddCommGroup V] [Module F V]
  {J : Type} [LinearOrder J]

def diff (f : V → F) (x : V) : V → F := fun u => f (u+x) - f u

def third (f : V → F) (u x y z : V) : F :=
  diff (diff (diff f x) y) z u

omit [Module F V] in
theorem third_add (p q : V → F) (u x y z : V) :
    third (fun v => p v + q v) u x y z = third p u x y z + third q u x y z := by
  have h (a b : V → F) (v : V) : diff (fun w => a w + b w) v =
      fun w => diff a v w + diff b v w := by
    funext w
    exact add_sub_add_comm _ _ _ _
  unfold third
  rw [h,h,h]

theorem third_quadratic {p : V → F} (hp : IsQuadratic p) (u x y z : V) :
    third p u x y z = 0 := by
  obtain ⟨B,hb⟩ := scalar_polar hp
  have hd (t : V) : diff p x t = B t x - p 0 - p x := by
    rw [← hb,diff,add_sub_cancel_right,add_sub_cancel_right]
    rw [sub_eq_add_neg, show -p t = p t from neg_eq_of_add_eq_zero_right (twice _)]
  have h2 (t : V) : diff (diff p x) y t = B y x := by
    change diff p x (t+y) - diff p x t = _
    rw [hd,hd,map_add,LinearMap.add_apply]
    abel
  change diff (diff p x) y (u+z) - diff (diff p x) y u = _
  rw [h2,h2,sub_self]

def monomial (e : Edge J) (x : J → F) : F := x e.a * x e.b * x e.c

def poly : List (Edge J) → (J → F) → F
  | [], _ => 0
  | e :: es, x => monomial e x + poly es x

variable [Fintype J]

private lemma eval_pair (a b : J) (s : F) (y z : J → F) :
    ∑ j, ∑ k, s*y j*z k*algebraMap F F (pairMatrix a b j k) =
    s*y a*z b+s*y b*z a := by
  have single (a b : J) : ∑ j, ∑ k, s*y j*z k*
      algebraMap F F ((Pi.single a (Pi.single b 1) : J → J → F) j k) = s*y a*z b := by
    rw [sum_eq_single a]
    · rw [sum_eq_single b]
      · simp
      · intro j _ h
        simp [Pi.single_eq_of_ne h]
      · simp
    · intro i _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  simp only [pairMatrix,Pi.add_apply,map_add,mul_add,sum_add_distrib,single]

theorem third_atom (e : Edge J) (u x y z : J → F) :
    third (monomial e) u x y z = ev (link e) x y z := by
  have calcEv : ev (link e) x y z =
      (x e.a*y e.b*z e.c + x e.a*y e.c*z e.b) +
      (x e.b*y e.a*z e.c + x e.b*y e.c*z e.a) +
      (x e.c*y e.a*z e.b + x e.c*y e.b*z e.a) := by
    simp only [ev,link,Pi.add_apply,map_add,mul_add,sum_add_distrib]
    congr 1
    · congr 1
      · rw [sum_eq_single e.a]
        · simpa using eval_pair e.b e.c (x e.a) y z
        · intro i _ hi
          simp [hi]
        · simp
      · rw [sum_eq_single e.b]
        · simpa using eval_pair e.a e.c (x e.b) y z
        · intro i _ hi
          simp [hi]
        · simp
    · rw [sum_eq_single e.c]
      · simpa using eval_pair e.a e.b (x e.c) y z
      · intro i _ hi
        simp [hi]
      · simp
  rw [calcEv]
  simp only [third,diff,monomial,Pi.add_apply]
  ring

/-- This records the cubic part by an explicit list of squarefree coordinate products. -/
def CubicPart (p : (J → F) → F) (es : List (Edge J)) : Prop :=
  ∀ u x y z, third p u x y z = ev (polar es) x y z

theorem poly_part (es : List (Edge J)) : CubicPart (poly es) es := by
  intro u x y z
  induction es with
  | nil => simp [third,diff,poly,polar,ev]
  | cons e es ih =>
    change third (fun v => monomial e v + poly es v) u x y z = _
    rw [third_add,third_atom,ih]
    simp only [polar,ev,Pi.add_apply,map_add,mul_add,sum_add_distrib]

theorem cubic_part (es : List (Edge J)) {q : (J → F) → F} (hq : IsQuadratic q) :
    CubicPart (fun v => poly es v + q v) es := by
  intro u x y z
  rw [third_add,third_quadratic hq,add_zero,poly_part es u x y z]

end Cubic
#print axioms Cubic.cubic_part
