module
public import Quad.Descent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section
open Finset Module Quad Quad.Descent
namespace Cubic
namespace Flag

/-! Coordinate descent with a bound on each codimension. -/

variable {I J K : Type} [Fintype I] [Fintype J] [Field K] [Algebra F K]

omit [Fintype I] [Fintype J] in
private lemma fixed_value {x : K} (h : x^2 = x) : ∃ y : F, algebraMap F K y = x := by
  have hz : x * (x-1) = 0 := by rw [mul_sub,← sq,h,mul_one,sub_self]
  rcases mul_eq_zero.mp hz with h0 | h1
  · exact ⟨0,(map_zero _).trans h0.symm⟩
  · exact ⟨1,(map_one _).trans (sub_eq_zero.mp h1).symm⟩

/-- A basis among the restricted coordinate projections determines a vector
of the subspace uniquely. Binary values on those coordinates therefore lift
to binary values on every coordinate by Frobenius stability. -/
private lemma binary_projection (S : Submodule K (I → K))
    (hs : ∀ x ∈ S, (fun i => x i^2) ∈ S) :
    ∃ A : Submodule F (I → F), cod A ≤ cod S ∧
      ∀ x ∈ A, (fun i => algebraMap F K (x i)) ∈ S := by
  classical
  let v : I → Dual K S := fun i =>
    (LinearMap.proj i : (I → K) →ₗ[K] K).domRestrict S
  have hv : Submodule.span K (Set.range v) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    have h : ∃ i, x.val i ≠ 0 := by
      by_contra! he
      exact hx (Subtype.ext (funext he))
    obtain ⟨i,hi⟩ := h
    exact ⟨v i,⟨i,rfl⟩,hi⟩
  obtain ⟨P,u,hu,hspan,hind⟩ := exists_linearIndependent' K v
  let : Fintype P := Fintype.ofInjective u hu
  let b : Basis P K (Dual K S) := Basis.mk hind (hspan.trans hv).ge
  let e : S ≃ₗ[K] (P → K) :=
    (Module.evalEquiv K S).trans (b.constr (M' := K) K).symm
  have he (x : S) (p : P) : e x p = x.val (u p) := by
    change b p x = _
    rw [show b p = v (u p) from Basis.mk_apply _ _ _]
    rfl
  let extend : (I → F) →ₗ[F] (I → K) := LinearMap.pi fun i =>
    (Algebra.linearMap F K).comp (LinearMap.proj i)
  let A := (S.restrictScalars F).comap extend
  let f : A →ₗ[F] (P → F) := LinearMap.pi fun p =>
    (LinearMap.proj (u p) : (I → F) →ₗ[F] F).domRestrict A
  have hsurj : Function.Surjective f := by
    intro y
    let x := e.symm (fun p => algebraMap F K (y p))
    have hx (p : P) : x.val (u p) = algebraMap F K (y p) := by
      rw [← he]
      exact congrFun (e.apply_symm_apply _) p
    let x' : S := ⟨fun i => x.val i ^ 2,hs _ x.property⟩
    have heq : x' = x := by
      apply e.injective
      funext p
      rw [he,he]
      change x.val (u p) ^ 2 = x.val (u p)
      rw [hx,← map_pow,sq,square]
    have hfix (i : I) : x.val i ^ 2 = x.val i :=
      congrFun (congrArg Subtype.val heq) i
    choose z hz using fun i => fixed_value (hfix i)
    have hzA : z ∈ A := by
      change (fun i => algebraMap F K (z i)) ∈ S
      rw [funext hz]
      exact x.property
    refine ⟨⟨z,hzA⟩,?_⟩
    funext p
    exact (algebraMap F K).injective ((hz (u p)).trans (hx p))
  refine ⟨A,?_,fun _ hx => hx⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  have h₁ := A.finrank_quotient_add_finrank
  have h₂ := S.finrank_quotient_add_finrank
  rw [Module.finrank_pi] at hle h₁
  rw [e.finrank_eq,Module.finrank_pi,Module.finrank_pi] at h₂
  unfold cod
  omega

theorem binary_rect (B : T3 I J) (S : Submodule K (I → K)) (H : Submodule K (J → K))
    (hs : ∀ x ∈ S, (fun i => x i^2) ∈ S) (hh : ∀ x ∈ H, (fun j => x j^2) ∈ H)
    (h : Rect B S H H) :
    ∃ (A : Submodule F (I → F)) (V : Submodule F (J → F)),
      cod A + cod V ≤ cod S + cod H ∧ Rect B A V V := by
  obtain ⟨A,ha,ea⟩ := binary_projection S hs
  obtain ⟨V,hv,ev'⟩ := binary_projection H hh
  refine ⟨A,V,Nat.add_le_add ha hv,?_⟩
  intro a ha' x hx y hy
  apply (algebraMap F K).injective
  have hz := h _ (ea a ha') _ (ev' x hx) _ (ev' y hy)
  simpa [ev,map_sum,map_mul] using hz

end Flag
end Cubic
