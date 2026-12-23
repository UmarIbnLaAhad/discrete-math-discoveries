module

public import Quad.SpecBase
public import Quad.SpecRootLinear
public import Quad.SpecRootTruncate

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

namespace Quad.Ext
open MvPolynomial Finset

variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder J]
  [DecidableEq I] [Field K] {k : ℕ}

namespace SpecRoot

omit [Fintype I] [DecidableEq I] [Fintype J] [LinearOrder J] in
private lemma cancel {c : MvPolynomial I K} (hc : c ≠ 0) {u v : E J (MvPolynomial I K)}
    (h : c • u = c • v) : u = v := by
  funext t
  exact mul_left_cancel₀ hc (congrFun h t)

omit [Fintype I] [Fintype J] [LinearOrder J] in
private theorem divisible (i : I) (b : K) (s : E J (MvPolynomial I K))
    (hs : ∀ t, putAt i b (s t) = 0) :
    ∃ u : E J (MvPolynomial I K), s = (X i - C b) • u := by
  have h (t) : X i - C b ∣ s t := by
    have h₀ := put_remainder i b (s t)
    rwa [hs,sub_zero] at h₀
  choose u hu using h
  exact ⟨u,funext hu⟩

variable [CharP K 2]

omit [Fintype I] in
private theorem descend (i : I) (b : K) (M : J → J → MvPolynomial I K)
    {z w : E J (MvPolynomial I K)} (hz : cycle k M z)
    (hw : step M w = (X i - C b) • z) {l : ℕ} (hl : small l w) :
    bad l (fun j j' => putAt i b (M j j')) := by
  let f := putAt i b
  let N (j j' : J) := f (M j j')
  have hc : f (X i - C b) = 0 := by
    simp only [f,map_sub,put_variable,put_const,↓reduceIte,sub_self]
  refine ⟨fun t => f (w t),?_,?_,?_⟩
  · intro t ht
    exact (congrArg f (hl t ht)).trans (map_zero f)
  · rw [← step_map]
    funext t
    rw [hw,Pi.smul_apply,smul_eq_mul,map_mul,hc,zero_mul]
    rfl
  · rintro ⟨y,hy⟩
    change step N y = (fun t => f (w t)) at hy
    have fixed : (fun j j' => f (N j j')) = N :=
      funext fun j => funext fun j' => put_fixed i b (M j j')
    have hf := step_map f N y
    rw [fixed,hy] at hf
    have hf' : (fun t => f (f (w t))) = (fun t => f (w t)) :=
      funext fun t => put_fixed i b (w t)
    have same : (fun t => f (step M y t)) = fun t => f (w t) := by
      rw [step_map]
      exact hf.symm.trans hf'
    obtain ⟨u,hu⟩ := divisible i b (w - step M y) (by
      intro t
      change f (w t - step M y t) = 0
      rw [map_sub,congrFun same t,sub_self])
    apply hz.2.2
    refine ⟨u,cancel (factor_ne i b) ?_⟩
    rw [← step_smul,← hu,← hw]
    have he := step_add M (w-step M y) (step M y)
    rw [sub_add_cancel,step_sq,add_zero] at he
    exact he.symm

omit [Fintype I] in
theorem drop_degree (i : I) (b : K) (M : J → J → MvPolynomial I K)
    {z w : E J (MvPolynomial I K)} (hz : cycle k M z)
    (hw : step M w = (X i - C b) • z) :
    ∃ l : ℕ, l+2 ≤ k ∧ bad l (fun j j' => putAt i b (M j j')) := by
  have nn : step M w ≠ 0 := by
    intro he
    have hzero : z = 0 := cancel (factor_ne i b)
      (hw.symm.trans (he.trans (smul_zero _).symm))
    exact hz.2.2 ⟨0,(step_zero M).trans hzero.symm⟩
  have hsmall : small k (step M w) := by
    rw [hw]
    exact small_smul hz.1 _
  obtain ⟨l,hl,v,hv,he⟩ := low_witness M w hsmall nn
  exact ⟨l,hl,descend i b M hz (he.trans hw) hv⟩

end SpecRoot

/-- If a nonzero cohomology class is annihilated by a univariate
polynomial, some scalar specialization admits a nonzero class at
least two exterior degrees lower. -/
theorem root_step {I J K : Type} [Fintype I] [Fintype J] [LinearOrder J]
    [DecidableEq I] [Field K] [IsAlgClosed K] [CharP K 2] {k : ℕ} (i : I)
    (M : J → J → MvPolynomial I K) (z : E J (MvPolynomial I K))
    (hz : cycle k M z) (ht : killed i M z) :
    ∃ (b : K) (l : ℕ), l+2 ≤ k ∧ bad l (fun j j' => putAt i b (M j j')) := by
  obtain ⟨b,y,w,hy,hw⟩ := SpecRoot.select_factor i M z hz ht
  exact ⟨b,SpecRoot.drop_degree i b M hy hw⟩

end Quad.Ext

#print axioms Quad.Ext.root_step

