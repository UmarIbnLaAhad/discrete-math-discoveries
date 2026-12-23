module

public import Quad.SpecBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

namespace Quad.Ext
open MvPolynomial Finset

variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder J]
  [DecidableEq I] [Field K] {k : ℕ}

namespace SpecRoot

omit [Fintype I] [DecidableEq I] in
lemma factor_ne (i : I) (b : K) : X i - C b ≠ (0 : MvPolynomial I K) := by
  intro h
  have h' := congrArg (eval (fun _ : I => b + 1)) h
  simp only [map_sub,eval_X,eval_C,map_zero,add_sub_cancel_left] at h'
  exact one_ne_zero h'

omit [Fintype I] [DecidableEq I] in
private lemma scalar_constant (i : I) (b : K) : univAt i (Polynomial.C b) = C b := by
  change Polynomial.aeval (X i : MvPolynomial I K) (Polynomial.C b) = _
  rw [Polynomial.aeval_C,MvPolynomial.algebraMap_eq]

omit [Fintype I] [DecidableEq I] in
private lemma scalar_variable (i : I) : univAt (K:=K) i Polynomial.X = X i :=
  Polynomial.aeval_X _

omit [Fintype I] [DecidableEq I] [Fintype J] [LinearOrder J] in
lemma small_smul {z : E J (MvPolynomial I K)} (hz : small k z)
    (a : MvPolynomial I K) : small k (a • z) := by
  intro t ht
  rw [Pi.smul_apply,hz t ht,smul_zero]

omit [Fintype I] [DecidableEq I] in
/-- Choose a univariate annihilator of minimal degree. Removing one
linear factor produces another cycle whose class is still nonzero. -/
theorem select_factor [IsAlgClosed K] (i : I) (M : J → J → MvPolynomial I K)
    (z : E J (MvPolynomial I K)) (hz : cycle k M z) (ht : killed i M z) :
    ∃ (b : K) (y w : E J (MvPolynomial I K)),
      cycle k M y ∧ step M w = (X i - C b) • y := by
  classical
  let A (n : ℕ) := ∃ p : Polynomial K, p ≠ 0 ∧ p.natDegree = n ∧
      ∃ w : E J (MvPolynomial I K), step M w = univAt i p • z
  have he : ∃ n, A n := by
    obtain ⟨p,hp,hw⟩ := ht
    exact ⟨_,p,hp,rfl,hw⟩
  obtain ⟨p,hp,heq,w,hw⟩ := Nat.find_spec he
  have hd : p.degree ≠ 0 := by
    intro h0
    have ep := Polynomial.eq_C_of_degree_eq_zero h0
    have ha : p.coeff 0 ≠ 0 := by
      intro h
      rw [h,map_zero] at ep
      exact hp ep
    apply hz.2.2
    refine ⟨(C ((p.coeff 0)⁻¹) : MvPolynomial I K) • w,?_⟩
    rw [step_smul,hw]
    have hc : univAt i p = C (p.coeff 0) := (congrArg (univAt i) ep).trans (scalar_constant _ _)
    rw [hc,smul_smul,← map_mul,inv_mul_cancel₀ ha,map_one,one_smul]
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_root p hd
  obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr hb
  have hn : q ≠ 0 := by
    intro h
    rw [h,mul_zero] at hq
    exact hp hq
  have hlt : q.natDegree < Nat.find he := by
    rw [← heq,hq,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero b) hn,
      Polynomial.natDegree_X_sub_C]
    omega
  refine ⟨b,univAt i q • z,w,⟨small_smul hz.1 _,?_,?_⟩,?_⟩
  · rw [step_smul,hz.2.1,smul_zero]
  · intro h
    exact Nat.find_min he hlt ⟨q,hn,rfl,h⟩
  · rw [hw,hq,map_mul,map_sub,scalar_variable,scalar_constant,mul_smul]

omit [Fintype I] in
lemma put_const (i : I) (b a : K) : putAt i b (C a) = C a := by
  change aeval (R:=K) (fun j => if j = i then C b else X j) (C a) = _
  rw [aeval_C,MvPolynomial.algebraMap_eq]

omit [Fintype I] in
lemma put_variable (i : I) (b : K) (j : I) :
    putAt i b (X j) = if j = i then C b else X j := by
  change aeval (R:=K) (fun j => if j = i then C b else X j) (X j) = _
  rw [aeval_X]

omit [Fintype I] in
lemma put_fixed (i : I) (b : K) (p : MvPolynomial I K) :
    putAt i b (putAt i b p) = putAt i b p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [put_const,put_const]
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,map_mul,hp,put_variable]
    split
    · rw [put_const]
    · rename_i h
      rw [put_variable,ite_eq_right h]

omit [Fintype I] in
lemma put_remainder (i : I) (b : K) (p : MvPolynomial I K) :
    X i - C b ∣ p - putAt i b p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [put_const,sub_self]; exact dvd_zero _
  | add p q hp hq =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p j hp =>
    rw [map_mul]
    have he : p * X j - putAt i b p * putAt i b (X j) =
        (p - putAt i b p) * X j + putAt i b p * (X j - putAt i b (X j)) := by ring
    rw [he]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    rw [put_variable]
    by_cases h : j = i
    · rw [ite_eq_left h,h]
    · rw [ite_eq_right h,sub_self]
      exact dvd_zero _

end SpecRoot
end Quad.Ext

#print axioms Quad.Ext.SpecRoot.select_factor
#print axioms Quad.Ext.SpecRoot.put_remainder

