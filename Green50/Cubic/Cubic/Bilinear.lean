module
public import Cubic.Equation

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Quad Finset Module

namespace Cubic
variable {V : Type} [AddCommGroup V] [Module F V]

def second (f : V → F) (x y : V) : F := f (x+y) - f x - f y + f 0

omit [Module F V] in
theorem second_symm (f : V → F) (x y : V) : second f x y = second f y x := by
  rw [second,second,add_comm x y,sub_right_comm]

omit [Module F V] in
theorem second_add (f : V → F) (h : ∀ x y z, third f 0 x y z = 0) (x y z : V) :
    second f (x+y) z = second f x z + second f y z := by
  have he := h z y x
  simp only [third,diff,zero_add] at he
  have h' : second f (x+y) z - (second f x z + second f y z) = 0 := by
    rw [← he]
    unfold second
    abel
  exact sub_eq_zero.mp h'

theorem second_scale (f : V → F) (c : F) (x y : V) :
    second f (c • x) y = c • second f x y := by
  rcases (show ∀ t : F, t = 0 ∨ t = 1 by decide) c with rfl|rfl
  · rw [zero_smul,zero_smul,second,zero_add]
    abel
  · simp

def bilinear (f : V → F) (h : ∀ x y z, third f 0 x y z = 0) :
    V →ₗ[F] V →ₗ[F] F where
  toFun x := {
    toFun := second f x
    map_add' := by
      intro y z
      rw [second_symm,second_add f h,second_symm f y,second_symm f z]
    map_smul' := by
      intro c y
      change second f x (c • y) = c • second f x y
      rw [second_symm,second_scale,second_symm] }
  map_add' x y := LinearMap.ext fun z => second_add f h x y z
  map_smul' c x := LinearMap.ext fun y => second_scale f c x y

theorem bilinear_polar (f : V → F) (h : ∀ x y z, third f 0 x y z = 0) (x y : V) :
    f (x+y)+f x+f y+f 0 = bilinear f h x y := by
  change _ = second f x y
  have hneg (v : F) : -v = v := neg_eq_of_add_eq_zero_right (twice _)
  simp only [second,sub_eq_add_neg,hneg]

variable {I : Type} [Fintype I]

def locus (p : I → V → F) : Set V := {x | ∀ i, p i x = 0}

theorem to_system (f : I → V → F) (h : ∀ i x y z, third (f i) 0 x y z = 0) :
    ∃ B : Family F (I → F) V,
        Polar (combined f) B ∧ zeros (combined f) = locus f := by
  classical
  refine ⟨combinedForm (fun i => bilinear (f i) (h i)),?_,?_⟩
  · intro x y u
    change (∑ i, u i * f i (x+y)) + (∑ i, u i * f i x) + (∑ i, u i * f i y) +
      (∑ i, u i * f i 0) = (∑ i, u i • bilinear (f i) (h i)) x y
    simp only [← sum_add_distrib,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_add,← mul_add,← mul_add,bilinear_polar (f i) (h i)]
  · ext x
    change combined f x = 0 ↔ ∀ i, f i x = 0
    constructor
    · intro e i
      have he := DFunLike.congr_fun e (Pi.single i 1)
      change (∑ j, (Pi.single i (1:F) : I → F) j * f j x) = 0 at he
      simpa [Pi.single_apply] using he
    · intro e
      apply LinearMap.ext
      intro u
      change (∑ j, u j * f j x) = 0
      simp [e]

end Cubic
#print axioms Cubic.to_system
