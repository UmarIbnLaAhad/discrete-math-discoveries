module
public import Quad.Tensor
public import Quad.DescentFlags

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public noncomputable section
open Finset Module
namespace Quad
namespace Descent

variable {I J : Type} [Fintype I] [Fintype J]
  {K : Type} [Field K] [Algebra F K]


omit [Algebra F K] in
/-- Zero on an adapted subspace, one on the remaining directions. -/
private theorem binary_cut (U : Submodule K (I → K)) :
    ∃ (e : Basis I K (I → K)) (f : I → ℝ), cut e f 1 = U ∧
      (∀ i, 0 ≤ f i) ∧ (∀ i, f i ≤ 1) ∧ (∑ i, f i) = (cod U : ℝ) := by
  classical
  obtain ⟨e,he⟩ := basis_cut U
  let f : I → ℝ := fun i => if e i ∈ U then 0 else 1
  change cut e f 1 = U at he
  refine ⟨e,f,he,?_,?_,?_⟩
  · intro i
    unfold f
    split <;> norm_num
  · intro i
    unfold f
    split <;> norm_num
  · have h := cod_cut e f 1
    rw [he] at h
    rw [h,card_filter,Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : e i ∈ U <;> simp [f,hi]

private lemma ev_symm {B : T3 I J} (hb : AltArray B)
    (a : I → K) (x y : J → K) : ev B a x y = ev B a y x := by
  unfold ev
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [hb.2 i k j]
  ring

/-- Start the optimization in a common basis of the two input flags.
Each input direction pays half of the number of flags excluding it. -/
theorem initial {B : T3 I J} (hb : AltArray B) (h : RectBound K B) :
    ∃ u v f g, Trial (K:=K) B u v f g := by
  obtain ⟨S,X,Y,bd,rect⟩ := h
  obtain ⟨u,f,hS,hf0,hf1,hfs⟩ := binary_cut S
  obtain ⟨v₁,a,hX,ha0,ha1,has⟩ := binary_cut X
  obtain ⟨v₂,b,hY,hb0,hb1,hbs⟩ := binary_cut Y
  obtain ⟨v,p,q,hp,hq⟩ := common_cut v₁ v₂ a b
  let g (j : J) := (a (p j)+b (q j))/2
  refine ⟨u,v,f,g,hf0,hf1,?_,?_,?_,?_⟩
  · intro j
    unfold g
    linarith only [ha0 (p j),hb0 (q j)]
  · intro j
    unfold g
    linarith only [ha1 (p j),hb1 (q j)]
  · have identity : cod S + finrank K S = Fintype.card I :=
      S.finrank_quotient_add_finrank.trans (Module.finrank_pi K)
    have aux : 12*cod S+cod X+cod Y+1 ≤ 12*Fintype.card I := by omega
    have gs : 2 * ∑ j, g j = (cod X:ℝ) + cod Y := by
      unfold g
      rw [← sum_div,sum_add_distrib,Equiv.sum_comp p a,Equiv.sum_comp q b,has,hbs]
      ring
    unfold Cost
    rw [hfs,gs,← add_assoc]
    exact_mod_cast aux
  · intro i j k hn
    by_contra! lt
    unfold g at lt
    have us : u i ∈ S := by
      rw [← hS]
      exact in_cut u f (by linarith only [lt,ha0 (p j),ha0 (p k),hb0 (q j),hb0 (q k)])
    have inX (l) (hl : a (p l) < 1) : v l ∈ X := by
      rw [← hX,← hp]
      exact in_cut v (a ∘ p) hl
    have inY (l) (hl : b (q l) < 1) : v l ∈ Y := by
      rw [← hY,← hq]
      exact in_cut v (b ∘ q) hl
    have both : a (p j)+b (q k) < 1 ∨ a (p k)+b (q j) < 1 := by
      by_contra! h'
      linarith only [h'.1,h'.2,lt,hf0 i]
    apply hn
    rcases both with h'|h'
    · exact rect _ us _ (inX j (by linarith only [h',hb0 (q k)]))
        _ (inY k (by linarith only [h',ha0 (p j)]))
    · rw [ev_symm hb]
      exact rect _ us _ (inX k (by linarith only [h',hb0 (q j)]))
        _ (inY j (by linarith only [h',ha0 (p k)]))

end Descent

/-- Descend a vanishing rectangle to a square over the binary field.
An integer unit of slack suffices for compact minimisation. -/
theorem descend {I J : Type} [Fintype I] [Fintype J]
    {K : Type} [Field K] [Algebra F K] [IsAlgClosed K] [CharP K 2]
    (B : T3 I J) (hB : AltArray B) (h : RectBound K B) : BaseBound B := by
  obtain ⟨_,_,_,_,trial⟩ := Descent.initial hB h
  obtain ⟨_,_,_,_,best⟩ := Descent.best_exists trial
  exact best.descend

end Quad

#print axioms Quad.descend
