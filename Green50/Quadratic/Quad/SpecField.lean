module

public import Quad.SpecBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

namespace Quad.Ext
open Finset MvPolynomial

section
variable {I J K L : Type} [Fintype J] [LinearOrder J] [Field K] [Field L]

/-- Restrict scalars along f and split the copy of the ground field. -/
private theorem split_field (f : K →+* L) :
    ∃ g : L →+ K, (∀ a, g (f a) = a) ∧ (∀ a x, g (f a * x) = a * g x) := by
  let _ := f.toAlgebra
  let a := Algebra.linearMap K L
  have inj : Function.Injective a := f.injective
  obtain ⟨g,hg⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨g.toAddMonoidHom,fun x => LinearMap.congr_fun hg x,?_⟩
  intro x y
  change g (f x * y) = x * g y
  rw [← RingHom.algebraMap_toAlgebra f,← Algebra.smul_def,map_smul,smul_eq_mul]

private def coeffBack (g : L →+ K) : MvPolynomial I L →+ MvPolynomial I K where
  toFun p := AddMonoidAlgebra.map g p
  map_zero' := by
    apply MvPolynomial.ext
    intro m
    simp
  map_add' p q := by
    apply MvPolynomial.ext
    intro m
    simp

private theorem coeffBack_map (f : K →+* L) (g : L →+ K) (hg : ∀ a, g (f a) = a)
    (p : MvPolynomial I K) :
    coeffBack g (MvPolynomial.map f p) = p := by
  apply MvPolynomial.ext
  intro m
  change g ((MvPolynomial.map f p).coeff m) = p.coeff m
  rw [MvPolynomial.coeff_map,hg]

private theorem coeffBack_mul (f : K →+* L) (g : L →+ K)
    (hlin : ∀ a x, g (f a * x) = a * g x) (p : MvPolynomial I K) (w : MvPolynomial I L) :
    coeffBack g (MvPolynomial.map f p * w) = p * coeffBack g w := by
  classical
  apply MvPolynomial.ext
  intro m
  change g ((MvPolynomial.map f p * w).coeff m) = (p * coeffBack g w).coeff m
  rw [MvPolynomial.coeff_mul,MvPolynomial.coeff_mul,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_map,hlin]
  rfl

private theorem coeffBack_step (f : K →+* L) (g : L →+ K)
    (hlin : ∀ a x, g (f a * x) = a * g x) (M : J → J → MvPolynomial I K)
    (w : E J (MvPolynomial I L)) :
    (fun t => coeffBack g (step (fun i j => MvPolynomial.map f (M i j)) w t)) =
      step M (fun t => coeffBack g (w t)) := by
  funext T
  unfold step
  simp only [E,Finset.sum_apply,map_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · simp only [Pi.smul_apply,smul_eq_mul,coeffBack_mul f g hlin,up]
    split_ifs <;> simp
  · exact map_zero (coeffBack g)

end

/-- Extension of the coefficient field preserves a non-boundary cycle.
A boundary upstairs would retract coefficientwise to a boundary downstairs. -/
theorem bad_field {I J K L : Type} [Fintype I] [Fintype J] [LinearOrder J] [Field K] [Field L]
    (f : K →+* L) (M : J → J → MvPolynomial I K)
    {k : ℕ} (h : bad k M) :
    bad k (fun j j' => MvPolynomial.map f (M j j')) := by
  obtain ⟨z,hs,hz,nb⟩ := h
  refine ⟨fun t => MvPolynomial.map f (z t),?_,?_,?_⟩
  · intro T ht
    exact (congrArg (MvPolynomial.map f) (hs T ht)).trans (map_zero _)
  · rw [← step_map (MvPolynomial.map f) M z,hz]
    funext T
    exact map_zero _
  · rintro ⟨w,hw⟩
    obtain ⟨g,hg,hlin⟩ := split_field f
    apply nb
    refine ⟨fun t => coeffBack g (w t),?_⟩
    rw [← coeffBack_step f g hlin M w,hw]
    funext T
    exact coeffBack_map f g hg (z T)

end Quad.Ext

#print axioms Quad.Ext.bad_field
