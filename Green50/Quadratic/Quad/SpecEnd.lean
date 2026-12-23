module
public import Quad.ExtBasic
set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Finset MvPolynomial
namespace Quad.Ext
variable {I J K : Type} [Fintype J] [LinearOrder J] [Field K]

private theorem coefficient_step (d : I →₀ ℕ) (M : J → J → K)
    (z : E J (MvPolynomial I K)) :
    (fun T => (step (fun i j => C (M i j)) z T).coeff d) =
      step M (fun T => (z T).coeff d) := by
  funext T
  unfold step
  simp only [E,Finset.sum_apply,MvPolynomial.coeff_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · simp only [Pi.smul_apply,smul_eq_mul,coeff_C_mul,up]
    split_ifs <;> simp
  · simp

/-- When all entries are constant, a non-boundary cycle has some
coefficient which already witnesses nonzero cohomology over the field. -/
theorem bad_constant (M : J → J → K) {k : ℕ}
    (h : bad k (fun j j' => (C (M j j') : MvPolynomial I K))) :
    bad k M := by
  classical
  obtain ⟨z,hk,hz,hn⟩ := h
  by_contra hb
  have hc (d : I →₀ ℕ) : ∃ w, step M w = fun T => (z T).coeff d := by
    by_contra he
    apply hb
    refine ⟨_,?_,?_,he⟩
    · intro T hT
      simp [hk T hT]
    · rw [← coefficient_step,hz]
      funext T
      simp
  choose w hw using hc
  let D := univ.biUnion (fun T => (z T).support)
  let N : J → J → MvPolynomial I K := fun j j' => C (M j j')
  let W (d : I →₀ ℕ) : E J (MvPolynomial I K) := monomial d (1:K) • (fun T => C (w d T))
  have hs (d : I →₀ ℕ) (T : Finset J) :
      step N (W d) T = monomial d ((z T).coeff d) := by
    unfold W N
    rw [step_smul,← step_map C M (w d),hw,Pi.smul_apply,smul_eq_mul]
    rw [mul_comm,C_mul_monomial,mul_one]
  apply hn
  refine ⟨∑ d ∈ D, W d,?_⟩
  change step N _ = _
  rw [step_sum]
  funext T
  simp only [E,Finset.sum_apply,hs]
  refine Eq.trans ?_ (support_sum_monomial_coeff (z T))
  symm
  apply sum_subset (fun d hd => mem_biUnion.mpr ⟨T,mem_univ _,hd⟩)
  intro d _ hd
  have hz' : (z T).coeff d = 0 := not_not.mp (fun hh => hd (mem_support_iff.mpr hh))
  simp [hz']

end Quad.Ext
#print axioms Quad.Ext.bad_constant
