module

public import Quad.Triple

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

open Finset Module
namespace Quad
namespace Blocks

variable {K : Type} [Field K] {I J : Type}

private def pick (f : J → I) : (I → K) →ₗ[K] (J → K) where
  toFun x j := x (f j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem pick_apply (f : J → I) (x : I → K) (j : J) : pick f x j = x (f j) := rfl

private abbrev left : (J ⊕ J → K) →ₗ[K] (J → K) := pick Sum.inl
private abbrev right : (J ⊕ J → K) →ₗ[K] (J → K) := pick Sum.inr

private abbrev first : (I ⊕ (I ⊕ I) → K) →ₗ[K] (I → K) := pick Sum.inl
private abbrev second : (I ⊕ (I ⊕ I) → K) →ₗ[K] (I → K) :=
  pick (fun i => Sum.inr (Sum.inl i))
private abbrev cross : (I ⊕ (I ⊕ I) → K) →ₗ[K] (I → K) :=
  pick (fun i => Sum.inr (Sum.inr i))

private theorem image_kernel {V W : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (P : Submodule K V) (f : V →ₗ[K] W) :
    finrank K (P.map f) + finrank K ↥(P ⊓ LinearMap.ker f) = finrank K P := by
  have h := (f.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, ← Submodule.finrank_map_subtype_eq P,
    LinearMap.ker_domRestrict, Submodule.map_comap_eq, Submodule.range_subtype] at h
  exact h

variable [Fintype I] [Fintype J]

private theorem input_cost (H : Submodule K (J ⊕ J → K)) :
    cod (H.map left) + cod ((H ⊓ LinearMap.ker left).map right) = cod H := by
  let H' := H ⊓ LinearMap.ker left
  have hk : H' ⊓ LinearMap.ker right = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    change z = 0
    funext j
    cases j with
    | inl i => exact congrFun (LinearMap.mem_ker.mp hz.1.2) i
    | inr i => exact congrFun (LinearMap.mem_ker.mp hz.2) i
  have hx := image_kernel H left
  have hy := image_kernel H' right
  rw [hk,finrank_bot,add_zero] at hy
  have hd := H.finrank_quotient_add_finrank
  have hd₁ := (H.map left).finrank_quotient_add_finrank
  have hd₂ := (H'.map right).finrank_quotient_add_finrank
  rw [Module.finrank_pi,Fintype.card_sum] at hd
  rw [Module.finrank_pi] at hd₁ hd₂
  unfold cod
  unfold H' at *
  omega

private theorem output_dim (S : Submodule K (I ⊕ (I ⊕ I) → K)) :
    let S' := S ⊓ LinearMap.ker second
    let S'' := S' ⊓ LinearMap.ker cross
    finrank K (S.map second) + finrank K (S'.map cross) + finrank K (S''.map first) =
      finrank K S := by
  intro S' S''
  have hk : S'' ⊓ LinearMap.ker first = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    change z = 0
    funext j
    rcases j with i | (i | i)
    · exact congrFun (LinearMap.mem_ker.mp hz.2) i
    · exact congrFun (LinearMap.mem_ker.mp hz.1.1.2) i
    · exact congrFun (LinearMap.mem_ker.mp hz.1.2) i
  have hb := image_kernel S second
  have hc := image_kernel S' cross
  have ha := image_kernel S'' first
  rw [hk,finrank_bot,add_zero] at ha
  rw [ha,add_assoc,hc,hb]

variable [Algebra F K]

private theorem evaluate (B : T3 I J) (u : I ⊕ (I ⊕ I) → K) (x y : J ⊕ J → K) :
    ev (tripleArray B) u x y =
      ev B (first u) (left x) (left y) +
        (ev B (second u) (right x) (right y) +
          (ev B (cross u) (left x) (right y) + ev B (cross u) (right x) (left y))) := by
  simp only [ev,Fintype.sum_sum_type,tripleArray,map_zero,mul_zero,sum_const_zero,
    zero_add,add_zero,sum_add_distrib,first,second,cross,left,right,pick_apply]
  ac_rfl

private theorem zero_parameter (B : T3 I J) (x y : J → K) : ev B 0 x y = 0 := by
  simp [ev]

private theorem zero_left (B : T3 I J) (u : I → K) (y : J → K) : ev B u 0 y = 0 := by
  simp [ev]

private theorem zero_right (B : T3 I J) (u : I → K) (x : J → K) : ev B u x 0 = 0 := by
  simp [ev]

end Blocks

open Blocks

/-- Project the second diagonal block, then the cross block on its
kernel, then the first diagonal block on the common kernel. The three
rectangle costs sum to three times the original codimension. -/
theorem split_blocks {I J : Type} [Fintype I] [Fintype J] {K : Type} [Field K] [Algebra F K]
    (B : T3 I J) (h : UniformBound K (tripleArray B)) : RectBound K B := by
  obtain ⟨S,H,hcost,hvan⟩ := h
  let X := H.map left
  let Y := (H ⊓ LinearMap.ker left).map right
  let S' := S ⊓ LinearMap.ker second
  let S'' := S' ⊓ LinearMap.ker cross
  have hi : cod X + cod Y = cod H := input_cost H
  have ho : finrank K (S.map second) + finrank K (S'.map cross) + finrank K (S''.map first) =
      finrank K S := output_dim S
  by_cases hb : cod Y + cod Y < 12 * finrank K (S.map second)
  · refine ⟨S.map second,Y,Y,hb,?_⟩
    rintro _ ⟨u,hu,rfl⟩ _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have h := hvan u hu x hx.1 y hy.1
    rw [evaluate,LinearMap.mem_ker.mp hx.2,LinearMap.mem_ker.mp hy.2] at h
    simpa only [zero_left,zero_right,zero_add,add_zero] using h
  by_cases hc : cod X + cod Y < 12 * finrank K (S'.map cross)
  · refine ⟨S'.map cross,X,Y,hc,?_⟩
    rintro _ ⟨u,hu,rfl⟩ _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have h := hvan u hu.1 x hx y hy.1
    rw [evaluate,LinearMap.mem_ker.mp hu.2,LinearMap.mem_ker.mp hy.2] at h
    simpa only [zero_parameter,zero_right,zero_add,add_zero] using h
  refine ⟨S''.map first,X,X,by omega,?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have h := hvan u hu.1.1 x hx y hy
  rw [evaluate,LinearMap.mem_ker.mp hu.1.2,LinearMap.mem_ker.mp hu.2] at h
  simpa only [zero_parameter,add_zero] using h

end Quad

#print axioms Quad.split_blocks
