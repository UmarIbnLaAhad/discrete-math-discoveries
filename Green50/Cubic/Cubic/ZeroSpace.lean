module
public import Cubic.PowerBound
public import Cubic.FlagBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Finset Quad Module

namespace Cubic
variable {J : Type} [Fintype J] [LinearOrder J]

theorem cod_inf {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (A B : Submodule F V) : cod (A ⊓ B) ≤ cod A + cod B := by
  have h := A.finrank_sup_add_finrank_inf_eq B
  have h₁ := A.finrank_quotient_add_finrank
  have h₂ := B.finrank_quotient_add_finrank
  have h₃ := (A ⊓ B).finrank_quotient_add_finrank
  have h₄ := (A ⊔ B).finrank_le
  unfold cod
  omega

/-- The binary zero space bound without old quadratic relations. -/
theorem zero_space (es : List (Edge J)) :
    ∃ H : Submodule F (J → F), cod H ≤ 18 * size es ∧ Rect (polar es) H H H := by
  obtain ⟨K,iK,aK,cK,pK,S,W,hc,hr⟩ := rectangle_extension es
  obtain ⟨A,V,hb,he⟩ := descend_rect (polar es) S W hr
  refine ⟨A ⊓ V,?_,?_⟩
  · have := cod_inf A V
    omega
  · intro u hu x hx y hy
    exact he u hu.1 x hx.2 y hy.2

theorem common_space {I : Type} [Fintype I] (es : I → List (Edge J)) :
    ∃ H : Submodule F (J → F), cod H ≤ 18 * ∑ i, size (es i) ∧
      ∀ i, Rect (polar (es i)) H H H := by
  classical
  suffices h : ∀ S : Finset I, ∃ H : Submodule F (J → F),
      cod H ≤ 18 * ∑ i ∈ S, size (es i) ∧ ∀ i ∈ S, Rect (polar (es i)) H H H by
    simpa using h univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨⊤,?_,by simp⟩
    simp [cod,Submodule.finrank_quotient]
  | @insert i S hi ih =>
    obtain ⟨H,hc,he⟩ := ih
    obtain ⟨V,hv,hf⟩ := zero_space (es i)
    refine ⟨V ⊓ H,?_,?_⟩
    · rw [sum_insert hi]
      have := cod_inf V H
      omega
    · intro j hj u hu x hx y hy
      rcases mem_insert.mp hj with rfl|hs
      · exact hf u hu.1 x hx.1 y hy.1
      · exact he j hs u hu.2 x hx.2 y hy.2

end Cubic
#print axioms Cubic.zero_space
#print axioms Cubic.common_space
