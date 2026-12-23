module

public import Quad.Triple
import Quad.Iteration

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public noncomputable section
open Module Finset
open scoped Pointwise
namespace Quad
namespace Pencil

variable {I J U V : Type} [Fintype I] [Fintype J]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

private def coords (b : Basis I F U) (c : Basis J F V) (B : Family F U V) :
    T3 I J := fun i j k => B (b i) (c j) (c k)

private lemma double_zero (x : V) : x+x = 0 := by
  rw [← two_smul F x, show (2:F) = 0 by decide, zero_smul]

omit [Fintype I] [Fintype J] in
private lemma alt (b : Basis I F U) (c : Basis J F V)
    {q : V → Dual F U} {B : Family F U V} (hq : Polar q B) :
    AltArray (coords b c B) := by
  constructor
  · intro i j
    unfold coords
    rw [← hq, double_zero]
    calc
      _ = (q 0 (b i) + q 0 (b i)) + (q (c j) (b i) + q (c j) (b i)) := by abel
      _ = 0 := by rw [twice, twice, zero_add]
  · intro i j k
    unfold coords
    rw [← hq, ← hq, add_comm (c j) (c k)]
    abel

omit [Fintype I] in
private lemma eval_form (b : Basis I F U) (c : Basis J F V) (B : Family F U V)
    (i : I) (x y : J → F) :
    B (b i) (c.equivFun.symm x) (c.equivFun.symm y) =
      ∑ j, ∑ k, x j * y k * coords b c B i j k := by
  simp only [Basis.equivFun_symm_apply, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, coords, mul_sum, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma eval_coords (b : Basis I F U) (c : Basis J F V) (B : Family F U V)
    (u : I → F) (x y : J → F) :
    B (b.equivFun.symm u) (c.equivFun.symm x) (c.equivFun.symm y) =
      ev (coords b c B) u x y := by
  rw [Basis.equivFun_symm_apply]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    eval_form b c, ev, mul_sum, mul_assoc]
  rfl

private def left (c : Basis J F V) (z : J ⊕ J → F) : V :=
  c.equivFun.symm (fun j => z (.inl j))

private def right (c : Basis J F V) (z : J ⊕ J → F) : V :=
  c.equivFun.symm (fun j => z (.inr j))

private lemma left_add (c : Basis J F V) (z w : J ⊕ J → F) :
    left c (z+w) = left c z + left c w :=
  map_add c.equivFun.symm (fun j => z (.inl j)) (fun j => w (.inl j))

private lemma right_add (c : Basis J F V) (z w : J ⊕ J → F) :
    right c (z+w) = right c z + right c w :=
  map_add c.equivFun.symm (fun j => z (.inr j)) (fun j => w (.inr j))

private lemma left_zero (c : Basis J F V) : left c 0 = 0 := map_zero c.equivFun.symm

private lemma right_zero (c : Basis J F V) : right c 0 = 0 := map_zero c.equivFun.symm

private def cross (q : V → Dual F U) (v x y : V) (u : U) : F :=
  q (v+(x+y)) u + q x u + q y u

private lemma cross_polar {q : V → Dual F U} {B : Family F U V} (hq : Polar q B)
    (v x y z w : V) (u : U) :
    cross q v (x+z) (y+w) u + cross q v x y u + cross q v z w u + cross q v 0 0 u =
      B u x w + B u y z := by
  unfold cross
  rw [show x+z+(y+w)=x+y+(z+w) by abel, zero_add, add_zero]
  calc
    _ = (q (v+(x+y+(z+w))) u + q (v+(x+y)) u + q (v+(z+w)) u + q v u) +
        (q (x+z) u + q x u + q z u + q 0 u) +
        (q (y+w) u + q y u + q w u + q 0 u) := by abel
    _ = B u (x+y) (z+w) + B u x z + B u y w := by
      rw [Iteration.shifted_polar hq, hq, hq]
    _ = (B u x z + B u x z) + (B u y w + B u y w) + (B u x w + B u y z) := by
      simp only [map_add, LinearMap.add_apply]
      abel
    _ = _ := by rw [twice, twice, zero_add, zero_add]

private def equations (b : Basis I F U) (c : Basis J F V) (q : V → Dual F U)
    (v : V) (z : J ⊕ J → F) : I ⊕ I ⊕ I → F :=
  Sum.elim (fun i => q (left c z) (b i))
    (Sum.elim (fun i => q (right c z) (b i))
      (fun i => cross q v (left c z) (right c z) (b i)))

omit [Fintype I] in
private lemma no_solution (b : Basis I F U) (c : Basis J F V)
    (q : V → Dual F U) {v : V} (hv : v ∉ zeros q + zeros q + zeros q) (z : J ⊕ J → F) :
    equations b c q v z ≠ 0 := by
  intro hz
  have h₁ : q (left c z) = 0 := b.ext fun i => congrFun hz (.inl i)
  have h₂ : q (right c z) = 0 := b.ext fun i => congrFun hz (.inr (.inl i))
  have h₃ : q (v+(left c z+right c z)) = 0 := by
    refine b.ext fun i => ?_
    have he := congrFun hz (.inr (.inr i))
    change q (v+(left c z+right c z)) (b i) + q (left c z) (b i) + q (right c z) (b i) = 0 at he
    rw [h₁,h₂,LinearMap.zero_apply,add_zero,add_zero] at he
    exact he
  apply hv
  refine Set.mem_add.mpr ⟨left c z + right c z,
    Set.mem_add.mpr ⟨left c z,h₁,right c z,h₂,rfl⟩,v+(left c z+right c z),h₃,?_⟩
  rw [add_left_comm, double_zero, add_zero]

omit [Fintype I] in
private lemma no_zero (b : Basis I F U) (c : Basis J F V)
    {q : V → Dual F U} {B : Family F U V} (hq : Polar q B)
    (h : ¬fat (zeros q)) : NoZero (tripleArray (coords b c B)) := by
  obtain ⟨v,hv⟩ := not_forall.mp h
  refine ⟨equations b c q v, ?_, no_solution b c q hv⟩
  intro z w i
  rcases i with i | (i | i)
  · simp only [equations, Sum.elim_inl, left_add, left_zero, Fintype.sum_sum_type,
      tripleArray, mul_zero, sum_const_zero, add_zero]
    rw [hq]
    exact eval_form b c B i _ _
  · simp only [equations, Sum.elim_inr, Sum.elim_inl, right_add, right_zero,
      Fintype.sum_sum_type, tripleArray, mul_zero, sum_const_zero, zero_add]
    rw [hq]
    exact eval_form b c B i _ _
  · simp only [equations, Sum.elim_inr, left_add, right_add, left_zero, right_zero,
      cross_polar hq, Fintype.sum_sum_type, tripleArray, mul_zero, sum_const_zero,
      zero_add, add_zero]
    exact congrArg₂ (· + ·) (eval_form b c B i _ _) (eval_form b c B i _ _)

private lemma lift_bound [FiniteDimensional F V] (b : Basis I F U) (c : Basis J F V)
    (B : Family F U V) (h : BaseBound (coords b c B)) : Compress B 12 := by
  obtain ⟨S,X,hcost,hrect⟩ := h
  let f := b.equivFun.symm.toLinearMap
  let g := c.equivFun.symm.toLinearMap
  have hf : Function.Injective f := b.equivFun.symm.injective
  have hg : Function.Injective g := c.equivFun.symm.injective
  have hs : finrank F (S.map f) = finrank F S :=
    (Submodule.equivMapOfInjective f hf S).finrank_eq.symm
  have hx : finrank F (X.map g) = finrank F X :=
    (Submodule.equivMapOfInjective g hg X).finrank_eq.symm
  have hcod : cod (X.map g) = cod X := by
    have h₁ := X.finrank_quotient_add_finrank
    have h₂ := (X.map g).finrank_quotient_add_finrank
    have hv : finrank F V = finrank F (J → F) := c.equivFun.finrank_eq
    unfold cod
    omega
  refine ⟨S.map f,X.map g,by rw [hs,hcod]; exact hcost,?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (eval_coords b c B u x y).trans (hrect u hu x hx y hy)

end Pencil

/-- A missing vector gives a system on two copies of the input. Adding
the first two equations to the third leaves precisely the two off-diagonal
blocks in its polar form. -/
theorem pencil_of_coord
    (h : ∀ {I J : Type} [Fintype I] [Fintype J] (B : T3 I J),
      AltArray B → NoZero (tripleArray B) → BaseBound B) : PencilStatement := by
  intro U V _ _ _ _ _ _ q B hq hfat
  let b := Module.finBasis F U
  let c := Module.finBasis F V
  exact Pencil.lift_bound b c B
    (h _ (Pencil.alt b c hq) (Pencil.no_zero b c hq hfat))

end Quad

#print axioms Quad.pencil_of_coord

