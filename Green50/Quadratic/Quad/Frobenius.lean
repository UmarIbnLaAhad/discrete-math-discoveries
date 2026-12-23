module

public import Quad.Tensor

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

open Module Finset
namespace Quad


section Basis
variable {ι I K : Type} [Field K] [IsAlgClosed K] [CharP K 2]

/-- Apply the Frobenius automorphism to each coordinate of a basis.
Conjugating the coordinate equivalence by Frobenius preserves linearity. -/
def frobBasis (e : Basis ι K (I → K)) : Basis ι K (I → K) :=
  let σ := frobeniusEquiv K 2
  let p : (I → K) ≃ (I → K) := Equiv.piCongrRight (fun _ => σ.symm.toEquiv)
  let q : (ι →₀ K) ≃ (ι →₀ K) := Finsupp.mapRange.equiv σ.toEquiv (map_zero σ)
  Basis.ofRepr {
    toEquiv := p.trans (e.repr.toEquiv.trans q)
    map_add' := by
      intro x y
      have h : p (x + y) = p x + p y := funext fun i => map_add σ.symm (x i) (y i)
      ext a
      change σ (e.repr (p (x+y)) a) = σ (e.repr (p x) a) + σ (e.repr (p y) a)
      rw [h, map_add, Finsupp.add_apply, map_add]
    map_smul' := by
      intro c x
      have h : p (c • x) = σ.symm c • p x := funext fun i => map_mul σ.symm c (x i)
      ext a
      change σ (e.repr (p (c • x)) a) = c * σ (e.repr (p x) a)
      rw [h, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, σ.apply_symm_apply]
  }

@[simp] theorem frobBasis_apply (e : Basis ι K (I → K)) (a : ι) (i : I) :
    frobBasis e a i = (e a i)^2 := by
  let σ := frobeniusEquiv K 2
  have h : (Finsupp.mapRange.equiv σ.toEquiv (map_zero σ)).symm
      (Finsupp.single a (1 : K)) = Finsupp.single a (1 : K) := by
    apply (Finsupp.mapRange.equiv σ.toEquiv (map_zero σ)).symm_apply_eq.mpr
    simp [Finsupp.mapRange.equiv_apply, Finsupp.mapRange_single]
  change σ (e.repr.symm ((Finsupp.mapRange.equiv σ.toEquiv (map_zero σ)).symm
    (Finsupp.single a (1 : K))) i) = _
  rw [h, e.repr_symm_single_one]
  rfl

end Basis

section Descent
variable {I K : Type} [Field K]

/-- Some coordinate projections give an isomorphism on the subspace.
Their restrictions are obtained by extracting a basis of the dual. -/
private theorem chart [Fintype I] (S : Submodule K (I → K)) :
    ∃ (A : Type) (u : A → I) (_ : Function.Injective u) (e : S ≃ₗ[K] (A → K)),
      ∀ (x : S) (a : A), e x a = x.val (u a) := by
  let v : I → Dual K S := fun i =>
    (LinearMap.proj i : (I → K) →ₗ[K] K).domRestrict S
  have hv : Submodule.span K (Set.range v) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    have h : ∃ i, x.val i ≠ 0 := by
      by_contra! he
      exact hx (Subtype.ext (funext he))
    obtain ⟨i, hi⟩ := h
    exact ⟨v i, ⟨i,rfl⟩, hi⟩
  obtain ⟨A, u, hu, hs, hi⟩ := exists_linearIndependent' K v
  let b : Basis A K (Dual K S) := Basis.mk hi (hs.trans hv).ge
  let e : S ≃ₗ[K] (A → K) :=
    (Module.evalEquiv K S).trans (b.constr (M' := K) K).symm
  refine ⟨A, u, hu, e, ?_⟩
  intro x a
  change b a x = _
  rw [show b a = v (u a) from Basis.mk_apply _ _ _]
  rfl

variable [Algebra F K]

/-- Keep the binary vectors whose scalar extensions lie in the given space. -/
private def binaryPart (S : Submodule K (I → K)) : Submodule F (I → F) where
  carrier := {x | (fun i => algebraMap F K (x i)) ∈ S}
  zero_mem' := by
    change (fun i : I => algebraMap F K 0) ∈ S
    simp only [map_zero]
    exact S.zero_mem
  add_mem' := by
    intro x y hx hy
    change (fun i => algebraMap F K (x i + y i)) ∈ S
    simp only [map_add]
    exact S.add_mem (x := fun i => algebraMap F K (x i))
      (y := fun i => algebraMap F K (y i)) hx hy
  smul_mem' := by
    intro c x hx
    change (fun i => algebraMap F K (c * x i)) ∈ S
    simp only [map_mul]
    exact S.smul_mem (algebraMap F K c) (x := fun i => algebraMap F K (x i)) hx

private theorem binary_val {x : K} (hx : x ^ 2 = x) : ∃ y : F, algebraMap F K y = x := by
  have h : x * (x-1) = 0 := by rw [mul_sub, ← sq, hx, mul_one, sub_self]
  rcases mul_eq_zero.mp h with h0 | h1
  · exact ⟨0, (map_zero _).trans h0.symm⟩
  · exact ⟨1, (map_one _).trans (sub_eq_zero.mp h1).symm⟩

/-- The unique extension of any binary coordinate tuple is fixed by
squaring. The same coordinates thus identify the binary part with a
binary vector space of precisely the original dimension. -/
private theorem binary_rank [Fintype I] (S : Submodule K (I → K))
    (hS : ∀ x ∈ S, (fun i => x i ^ 2) ∈ S) :
    finrank F (binaryPart S) = finrank K S := by
  classical
  obtain ⟨A, u, hu, e, he⟩ := chart S
  let : Fintype A := Fintype.ofInjective u hu
  let f : binaryPart S →ₗ[F] (A → F) := LinearMap.pi fun a =>
    (LinearMap.proj (u a) : (I → F) →ₗ[F] F).domRestrict (binaryPart S)
  have hinj : Function.Injective f := by
    intro x y hxy
    let p : S := ⟨fun i => algebraMap F K (x.val i), x.property⟩
    let q : S := ⟨fun i => algebraMap F K (y.val i), y.property⟩
    have hpq : p = q := by
      apply e.injective
      funext a
      rw [he, he]
      exact congrArg (algebraMap F K) (congrFun hxy a)
    apply Subtype.ext
    funext i
    exact (algebraMap F K).injective (congrFun (congrArg Subtype.val hpq) i)
  have hsurj : Function.Surjective f := by
    intro y
    let x := e.symm (fun a => algebraMap F K (y a))
    have hxy (a : A) : x.val (u a) = algebraMap F K (y a) := by
      rw [← he]
      exact congrFun (e.apply_symm_apply _) a
    let x' : S := ⟨fun i => x.val i ^ 2, hS x.val x.property⟩
    have heq : x' = x := by
      apply e.injective
      funext a
      rw [he, he]
      change x.val (u a) ^ 2 = x.val (u a)
      rw [hxy, ← map_pow, sq, square]
    have hfix (i : I) : x.val i ^ 2 = x.val i :=
      congrFun (congrArg Subtype.val heq) i
    choose z hz using fun i => binary_val (hfix i)
    have hzS : z ∈ binaryPart S := by
      change (fun i => algebraMap F K (z i)) ∈ S
      rw [funext hz]
      exact x.property
    refine ⟨⟨z,hzS⟩, ?_⟩
    funext a
    exact (algebraMap F K).injective ((hz (u a)).trans (hxy a))
  rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, e.finrank_eq,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]

end Descent

/-- A vanishing rectangle stable under coordinatewise Frobenius descends
to the binary field with both dimensions and the strict bound unchanged. -/
theorem frob_rect {I J K : Type} [Fintype I] [Fintype J] [Field K] [Algebra F K]
    [IsAlgClosed K] [CharP K 2] (B : T3 I J) (S : Submodule K (I → K))
    (X : Submodule K (J → K))
    (hS : ∀ x ∈ S, (fun i => x i ^ 2) ∈ S)
    (hX : ∀ x ∈ X, (fun j => x j ^ 2) ∈ X)
    (bd : cod X < 12 * Module.finrank K S) (r : Rect B S X X) : BaseBound B := by
  refine ⟨binaryPart S, binaryPart X, ?_, ?_⟩
  · have h := X.finrank_quotient_add_finrank
    have h' := (binaryPart X).finrank_quotient_add_finrank
    rw [Module.finrank_fintype_fun_eq_card] at h
    rw [Module.finrank_fintype_fun_eq_card, binary_rank X hX] at h'
    rw [binary_rank S hS]
    unfold cod at bd ⊢
    omega
  · intro u hu x hx y hy
    apply (algebraMap F K).injective
    have hz := r (fun i => algebraMap F K (u i)) hu
      (fun j => algebraMap F K (x j)) hx (fun k => algebraMap F K (y k)) hy
    simpa [ev, map_sum, map_mul] using hz

end Quad

#print axioms Quad.frobBasis_apply
#print axioms Quad.frob_rect

