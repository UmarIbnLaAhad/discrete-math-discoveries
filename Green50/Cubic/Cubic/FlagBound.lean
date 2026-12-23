module
public import Cubic.FlagBinary
public import Cubic.FlagOpt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section
open Finset Module Quad Quad.Descent
namespace Cubic
namespace Flag


/-! Descent of a vanishing rectangle with a joint codimension bound. -/
variable {I J K : Type} [Fintype I] [Fintype J] [Field K]

private lemma binary_weights (S : Submodule K (I → K)) :
    ∃ (u : Basis I K (I → K)) (f : I → ℝ), cut u f 1 = S ∧
      (∀ i, 0 ≤ f i) ∧ (∀ i, f i ≤ 1) ∧ (∑ i, f i) = (cod S : ℝ) := by
  classical
  obtain ⟨u,hu⟩ := basis_cut S
  let f (i : I) : ℝ := if u i ∈ S then 0 else 1
  change cut u f 1 = S at hu
  refine ⟨u,f,hu,?_,?_,?_⟩
  · intro i
    unfold f
    split <;> norm_num
  · intro i
    unfold f
    split <;> norm_num
  · have hc := cod_cut u f 1
    rw [hu] at hc
    rw [hc,card_filter,Nat.cast_sum]
    exact sum_congr rfl fun i _ => by by_cases hi : u i ∈ S <;> simp [f,hi]

private lemma start [Algebra F K] (B : T3 I J)
    (S : Submodule K (I → K)) (H : Submodule K (J → K)) (h : Rect B S H H) :
    ∃ u v f g, Within (K:=K) B ((cod S : ℝ) + cod H) u v f g := by
  obtain ⟨u,f,hs,hf0,hf1,hfs⟩ := binary_weights S
  obtain ⟨v,g,hh,hg0,hg1,hgs⟩ := binary_weights H
  refine ⟨u,v,f,g,hf0,hf1,hg0,hg1,by rw [hfs,hgs],?_⟩
  intro i j k hn
  by_contra! hl
  rw [← hs,← hh] at h
  exact hn (h _ (in_cut u f (by linarith only [hl,hg0 j,hg0 k]))
    _ (in_cut v g (by linarith only [hl,hf0 i,hg0 k]))
    _ (in_cut v g (by linarith only [hl,hf0 i,hg0 j])))

/-- A direction discarded by the strict one-third cut costs at least one
third. Counting these directions controls the codimension. -/
private lemma third_cut (u : Basis I K (I → K)) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (cod (cut u f (1/3)) : ℝ) ≤ 3 * ∑ i, f i := by
  rw [cod_cut,card_filter,Nat.cast_sum,mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  by_cases hi : f i < 1/3
  · rw [ite_eq_right (not_not.mpr hi),Nat.cast_zero]
    linarith only [hf i]
  · rw [ite_eq_left hi,Nat.cast_one]
    linarith only [hi]

end Flag

/-- A vanishing rectangle over the algebraically closed extension descends
to the binary field with at most a threefold joint codimension cost.
The tensor need not be symmetric in its two input coordinates. -/
theorem descend_rect {I J K : Type} [Fintype I] [Fintype J] [Field K] [Algebra F K]
    [IsAlgClosed K] [CharP K 2] (B : T3 I J)
    (S : Submodule K (I → K)) (H : Submodule K (J → K)) (h : Rect B S H H) :
    ∃ (A : Submodule F (I → F)) (V : Submodule F (J → F)),
      cod A + cod V ≤ 3 * (cod S + cod H) ∧ Rect B A V V := by
  obtain ⟨_,_,_,_,init⟩ := Flag.start B S H h
  obtain ⟨u,v,f,g,best⟩ := Flag.optimal_exists init
  obtain ⟨hu,hv⟩ := best.unique best.frobenius
  obtain ⟨A,V,hcod,hrect⟩ := Flag.binary_rect B (cut u f (1/3)) (cut v g (1/3))
    (frob_stable _ (hu _)) (frob_stable _ (hv _)) (best.1.ok.rect (by norm_num))
  refine ⟨A,V,hcod.trans ?_,hrect⟩
  have hc : (cod (cut u f (1/3)) : ℝ) + cod (cut v g (1/3)) ≤
      3 * ((cod S : ℝ) + cod H) := by
    linarith only [Flag.third_cut u f best.1.f0,Flag.third_cut v g best.1.g0,best.1.budget]
  exact_mod_cast hc

#print axioms descend_rect
end Cubic
