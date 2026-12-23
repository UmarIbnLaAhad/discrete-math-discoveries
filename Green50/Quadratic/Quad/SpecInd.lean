module
public import Quad.SpecBase
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Finset MvPolynomial
namespace Quad.Ext
variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder J] [DecidableEq I] [Field K]

def point (P : Finset I) (a : I → K) : I → MvPolynomial I K :=
  fun i => if i ∈ P then X i else C (a i)

def fresh (a : I → K) (i : I) : I → RatFunc K :=
  Function.update (fun j => algebraMap K (RatFunc K) (a j)) i RatFunc.X

variable [CharP K 2] [Algebra F K]

omit [Fintype I] [CharP K 2] in
theorem fresh_free (a : I → K) (S : Finset I) (i : I) (_hi : i ∉ S)
    (hs : AlgebraicIndependent F (fun j : ↥S => a j.val)) :
    AlgebraicIndependent F (fun j : ↥(insert i S) => fresh a i j.val) := by
  have hy : AlgebraicIndependent K (fun _ : Unit => (RatFunc.X : RatFunc K)) :=
    algebraicIndependent_unique_type_iff.mpr RatFunc.transcendental_X
  have hh := hs.sumElim_comp hy
  let f : ↥(insert i S) → Unit ⊕ ↥S :=
    fun j => if h : j.val = i then .inl () else .inr ⟨j.val,(mem_insert.mp j.property).resolve_left h⟩
  have hf : Function.Injective f := by
    intro j k h
    apply Subtype.ext
    unfold f at h
    split_ifs at h <;> grind
  refine Eq.mp ?_ (hh.comp f hf)
  congr 1
  funext j
  simp only [Function.comp_apply,f,fresh]
  split
  next h => rw [h,Function.update_self]; rfl
  next h => rw [Function.update_of_ne h]; rfl

omit [Fintype I] [CharP K 2] in
theorem put_free (a : I → K) (S : Finset I) {i : I} (hi : i ∉ S) (b : K)
    (hs : AlgebraicIndependent F (fun j : ↥S => a j.val)) :
    AlgebraicIndependent F (fun j : ↥S => Function.update a i b j.val) := by
  have hh (j : ↥S) : Function.update a i b j.val = a j.val :=
    Function.update_of_ne (fun (h : j.val = i) => hi (h ▸ j.property)) _ _
  simpa only [hh] using hs

theorem binary_map {R R' : Type} [CommRing R] [CommRing R'] [Algebra F R] [Algebra F R']
    (f : R →+* R') (c : F) : f (algebraMap F R c) = algebraMap F R' c := by
  have h : ∀ x : F, x = 0 ∨ x = 1 := by decide
  rcases h c with h | h <;> simp [h]

omit [Fintype J] [LinearOrder J] [DecidableEq I] in
theorem map_matrix {R R' : Type} [CommRing R] [CommRing R'] [Algebra F R] [Algebra F R']
    (f : R →+* R') (B : T3 I J) (a : I → R) :
    (fun j j' => f (matrix B a j j')) = matrix B (fun i => f (a i)) := by
  funext j j'
  simp only [matrix,map_sum,map_mul,binary_map]

omit [Fintype I] [CharP K 2] [Algebra F K] in
theorem put_point (P : Finset I) {i : I} (hi : i ∉ P) (a : I → K) (b : K) :
    (fun j => putAt i b (point (insert i P) a j)) = point P (Function.update a i b) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [point,hi,putAt]
  · by_cases h' : j ∈ P <;> simp [point,h,h',putAt,Function.update_of_ne]

omit [Fintype I] [CharP K 2] [Algebra F K] in
theorem gen_point (P : Finset I) {i : I} (hi : i ∉ P) (a : I → K) :
    (fun j => genAt K i (point (insert i P) a j)) = point P (fresh a i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [point,hi,genAt,fresh]
  · by_cases h' : j ∈ P <;> simp [point,h,h',genAt,fresh,Function.update_of_ne]

omit [Fintype I] [CharP K 2] [Algebra F K] in
theorem ext_point {L : Type} [Field L] (P : Finset I) (a : I → K) (f : K →+* L) :
    (fun j => MvPolynomial.map f (point P a j)) = point P (fun i => f (a i)) := by
  funext j
  by_cases h : j ∈ P <;> simp [point,h]

end Quad.Ext
#print axioms Quad.Ext.fresh_free
