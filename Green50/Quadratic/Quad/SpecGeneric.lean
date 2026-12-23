module

public import Quad.SpecBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

namespace Quad.Ext
namespace Generic
open MvPolynomial Finset

variable {I J K : Type} [Field K]

/-- First move variable i into the univariate polynomial coefficient ring.
Only then pass to its fraction field. -/
private def extractVar [DecidableEq I] (i : I) :
    MvPolynomial I K →+* MvPolynomial I (Polynomial K) :=
  eval₂Hom (C.comp Polynomial.C) (fun j => if j = i then C Polynomial.X else X j)

private def restoreVar (i : I) :
    MvPolynomial I (Polynomial K) →+* MvPolynomial I K :=
  eval₂Hom (univAt i) X

private abbrev embed :
    MvPolynomial I (Polynomial K) →+* MvPolynomial I (RatFunc K) :=
  MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K))

private theorem embed_injective :
    Function.Injective (embed (I:=I) (K:=K)) :=
  MvPolynomial.map_injective _ (RatFunc.algebraMap_injective K)

private theorem embed_extract [DecidableEq I] (i : I) (p : MvPolynomial I K) :
    embed (extractVar i p) = genAt K i p := by
  have h : embed.comp (extractVar i) = genAt K i := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [extractVar,embed,genAt]
    · intro j
      by_cases he : j = i <;> simp [extractVar,embed,genAt,he]
  exact DFunLike.congr_fun h p

private theorem restore_extract [DecidableEq I] (i : I) (p : MvPolynomial I K) :
    restoreVar i (extractVar i p) = p := by
  have h : (restoreVar i).comp (extractVar i) = RingHom.id (MvPolynomial I K) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [extractVar,restoreVar,univAt]
    · intro j
      by_cases he : j = i <;> simp [extractVar,restoreVar,univAt,he]
  exact DFunLike.congr_fun h p

private theorem clear_entry (p : MvPolynomial I (RatFunc K)) :
    ∃ d : Polynomial K, d ≠ 0 ∧ ∃ a : MvPolynomial I (Polynomial K),
      embed a = embed (C d) * p := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    refine ⟨x.denom,x.denom_ne_zero,C x.num,?_⟩
    have h := (div_eq_iff (RatFunc.algebraMap_ne_zero x.denom_ne_zero)).mp x.num_div_denom
    rw [mul_comm] at h
    simp only [embed,MvPolynomial.map_C,← map_mul,h]
  | add p q hp hq =>
    obtain ⟨d,hd,a,ha⟩ := hp
    obtain ⟨e,he,b,hb⟩ := hq
    refine ⟨d*e,mul_ne_zero hd he,C e * a + C d * b,?_⟩
    rw [map_add,map_mul,map_mul,ha,hb,map_mul C,map_mul]
    ring
  | mul_X p j hp =>
    obtain ⟨d,hd,a,ha⟩ := hp
    refine ⟨d,hd,a * X j,?_⟩
    rw [map_mul,ha,mul_assoc]
    simp only [embed,MvPolynomial.map_X]

/-- One nonzero univariate denominator suffices for the entire cochain. -/
private theorem clear_vector {A : Type} [Fintype A] (w : A → MvPolynomial I (RatFunc K)) :
    ∃ d : Polynomial K, d ≠ 0 ∧ ∃ v : A → MvPolynomial I (Polynomial K),
      (fun t => embed (v t)) = embed (I:=I) (C d) • w := by
  classical
  have h (s : Finset A) : ∃ d : Polynomial K, d ≠ 0 ∧ ∀ t ∈ s,
      ∃ a : MvPolynomial I (Polynomial K), embed a = embed (C d) * w t := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_ne_zero,by simp⟩
    | @insert t s _ ih =>
      obtain ⟨d,hd,ha⟩ := ih
      obtain ⟨e,he,b,hb⟩ := clear_entry (w t)
      refine ⟨d*e,mul_ne_zero hd he,?_⟩
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨C d * b,by rw [map_mul,hb,map_mul C,map_mul,mul_assoc]⟩
      obtain ⟨a,ha⟩ := ha u hu
      refine ⟨C e * a,?_⟩
      rw [map_mul,ha,map_mul C,map_mul]
      ring
  obtain ⟨d,hd,hv⟩ := h univ
  choose v hv using (fun t => hv t (mem_univ t))
  exact ⟨d,hd,v,funext hv⟩

variable [Fintype J] [LinearOrder J] [DecidableEq I]

/-- An equality over the rational-function coefficient field descends
after clearing denominators and restoring variable i. -/
private theorem killed_of_boundary (i : I) (M : J → J → MvPolynomial I K)
    (z : E J (MvPolynomial I K)) (w : E J (MvPolynomial I (RatFunc K)))
    (hw : step (fun j j' => genAt K i (M j j')) w = (fun t => genAt K i (z t))) :
    killed i M z := by
  obtain ⟨d,hd,v,hv⟩ := clear_vector w
  let N := fun j j' => extractVar i (M j j')
  have hn : step N v = (C d : MvPolynomial I (Polynomial K)) •
      (fun t => extractVar i (z t)) := by
    have hh := step_map embed N v
    unfold N at hh
    simp only [embed_extract,hv,step_smul,hw] at hh
    funext t
    apply embed_injective
    refine (congrFun hh t).trans ?_
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,embed_extract]
  refine ⟨d,hd,fun t => restoreVar i (v t),?_⟩
  have h := step_map (restoreVar i) N v
  rw [hn] at h
  unfold N at h
  simp only [restore_extract,Pi.smul_apply,smul_eq_mul,map_mul] at h
  rw [← h]
  funext t
  rw [Pi.smul_apply,smul_eq_mul]
  simp only [restoreVar,eval₂Hom_C]

end Generic

/-- If no nonzero polynomial in variable i kills the given class, it
survives upon making i an independent transcendental coefficient. -/
theorem generic_step {I J K : Type} [Fintype I] [Fintype J] [LinearOrder J] [DecidableEq I]
    [Field K] {k : ℕ} (i : I) (M : J → J → MvPolynomial I K)
    (z : E J (MvPolynomial I K)) (hz : cycle k M z) (ht : ¬killed i M z) :
    bad k (fun j j' => genAt K i (M j j')) := by
  refine ⟨(fun t => genAt K i (z t)),?_,?_,?_⟩
  · intro t h
    exact (congrArg (genAt K i) (hz.1 t h)).trans (map_zero _)
  · rw [← step_map,hz.2.1]
    funext t
    exact map_zero _
  · rintro ⟨w,hw⟩
    exact ht (Generic.killed_of_boundary i M z w hw)

end Quad.Ext

#print axioms Quad.Ext.generic_step
