module
public import Quad.Result
public import Quad.Prescribed
set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Finset Module
open scoped Pointwise
namespace Quad

variable {V : Type} [AddCommGroup V] [Module F V]

/-- Over F₂ every polynomial of degree at most two is a constant,
a linear form and a sum of products of coordinate forms. The bilinear
form P here need not be symmetric. -/
def IsQuadratic (f : V → F) : Prop :=
  ∃ (c : F) (l : Dual F V) (P : V →ₗ[F] V →ₗ[F] F), ∀ x, f x = c + l x + P x x

def Variety (A : Set V) : Prop :=
  ∃ S : Set (V → F), (∀ f ∈ S, IsQuadratic f) ∧ A = {x | ∀ f ∈ S, f x = 0}

/-- The scalar polar formula is valid without any choice of coordinates. -/
theorem scalar_polar {f : V → F} (h : IsQuadratic f) :
    ∃ B : V →ₗ[F] V →ₗ[F] F, ∀ x y, f (x+y) + f x + f y + f 0 = B x y := by
  obtain ⟨c,l,P,hp⟩ := h
  refine ⟨P + LinearMap.flip P,?_⟩
  intro x y
  simp only [hp,map_add,map_zero,LinearMap.add_apply,LinearMap.flip_apply]
  calc
    _ = ((c+c)+(c+c)) + (l x+l x) + (l y+l y) + (P x x+P x x) +
        (P y y+P y y) + (P x y+P y x) := by abel
    _ = _ := by rw [twice c,twice (l x),twice (l y),twice (P x x),twice (P y y)]; simp

variable {ι : Type} [Fintype ι]

def combined (f : ι → V → F) (x : V) : Dual F (ι → F) where
  toFun u := ∑ i, u i * f i x
  map_add' u v := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' c u := by simp [mul_assoc,Finset.mul_sum]

def combinedForm (B : ι → V →ₗ[F] V →ₗ[F] F) : Family F (ι → F) V where
  toFun u := ∑ i, u i • B i
  map_add' u v := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c u := by simp [mul_smul,Finset.smul_sum]

theorem system_form (f : ι → V → F) (hf : ∀ i, IsQuadratic (f i)) :
    ∃ B : Family F (ι → F) V,
      Polar (combined f) B ∧ zeros (combined f) = {x | ∀ i, f i x = 0} := by
  classical
  choose b hb using fun i => scalar_polar (hf i)
  refine ⟨combinedForm b,?_,?_⟩
  · intro x y u
    change (∑ i, u i * f i (x+y)) + (∑ i, u i * f i x) + (∑ i, u i * f i y) +
      (∑ i, u i * f i 0) = (∑ i, u i • b i) x y
    simp only [← sum_add_distrib,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    apply sum_congr rfl
    intro i _
    rw [← mul_add,← mul_add,← mul_add,hb]
  · ext x
    change combined f x = 0 ↔ ∀ i, f i x = 0
    constructor
    · intro h i
      have hu := DFunLike.congr_fun h (Pi.single i 1)
      change (∑ j, (Pi.single i (1:F) : ι → F) j * f j x) = 0 at hu
      simpa [Pi.single_apply] using hu
    · intro h
      apply LinearMap.ext
      intro u
      change (∑ i, u i * f i x) = 0
      simp [h]

variable [FiniteDimensional F V]

/-- A direct statement for sets of solutions, without bounding how
many equations are given. -/
theorem polynomial_bogolyubov {A : Set V} (h : Variety A) (ha : A.Nonempty) :
    DensityResult A ∧
    (∃ H : Submodule F V, (cod H:ℝ) ≤ 29 * LogLoss A ∧ (H : Set V) ⊆ A+A+A+A) := by
  classical
  obtain ⟨S,hs,rfl⟩ := h
  let : Finite V := Module.finite_of_finite F
  let : Fintype ↥S := Fintype.ofFinite _
  let f : S → V → F := fun i => i.val
  obtain ⟨B,hb,he⟩ := system_form f (fun i => hs i.val i.property)
  have eq : zeros (combined f) = {x | ∀ g ∈ S, g x = 0} := by
    rw [he]; ext x; simp [f]
  rw [← eq] at ha ⊢
  exact ⟨quadratic_density _ B hb ha,four_linear _ B hb ha⟩

theorem given_solution (f : ι → V → F) (hf : ∀ i, IsQuadratic (f i))
    (a : V) (ha : ∀ i, f i a = 0) :
    let A := {x : V | ∀ i, f i x = 0}
    ∃ H : Submodule F V, cod H ≤ 13 * Fintype.card ι ∧
      (A ∩ coset a H) + (A ∩ coset a H) + (A ∩ coset a H) = coset a H := by
  dsimp only
  obtain ⟨B,hb,he⟩ := system_form f hf
  have h := prescribed _ B hb (a:=a) (by rw [he]; exact ha)
  rwa [he,finrank_pi] at h

end Quad
#print axioms Quad.polynomial_bogolyubov
#print axioms Quad.given_solution
