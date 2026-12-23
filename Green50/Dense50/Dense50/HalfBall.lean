module
public import Dense50.LowerModel
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
/-! Pairing the two values of a chosen coordinate in an odd binary cube. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
open Finset Real
open scoped Classical
namespace Dense50.Lower
variable {I : Type} [Fintype I] [DecidableEq I]

private def bitsOn (s : Finset I) : Cube I := fun j => if j ∈ s then 1 else 0

private lemma wt_bitsOn (s : Finset I) : wt (bitsOn s) = s.card := by
  have e : (univ.filter fun i => bitsOn s i ≠ 0) = s := by
    ext i
    by_cases h : i ∈ s <;> simp [bitsOn,h]
  exact congrArg Finset.card e

private lemma sum_bitsOn (g : Cube I → ℝ) :
    (∑ x, g x) = ∑ s : Finset I, g (bitsOn s) := by
  let e : Finset I ≃ Cube I := {
    toFun := bitsOn
    invFun := fun x => univ.filter (fun i => x i ≠ 0)
    left_inv := by
      intro s
      ext i
      by_cases h : i ∈ s <;> simp [bitsOn,h]
    right_inv := by
      intro x
      funext i
      rcases (show ∀ t : F, t=0 ∨ t=1 by decide) (x i) with h|h <;> simp [bitsOn,h] }
  exact (Fintype.sum_equiv e (fun s => g (bitsOn s)) g (fun _ => rfl)).symm

private lemma paired_sum (g : Cube I → ℝ) (i : I) :
    (∑ x, g x) = ∑ s ∈ (univ.erase i).powerset,
      (g (bitsOn s) + g (bitsOn (insert i s))) := by
  have e : (univ : Finset (Finset I)) = (insert i (univ.erase i)).powerset := by
    rw [insert_erase (mem_univ i)]
    ext a
    simp
  rw [sum_bitsOn, e, sum_powerset_insert (notMem_erase _ _), sum_add_distrib]

private lemma maj_test (g : Cube I → ℝ) :
    (∑ x, maj x * g x) = 2 * (∑ x ∈ ball I, g x) - ∑ x, g x := by
  rw [ball,sum_filter,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold maj
  split <;> ring

private lemma maj_vanishes (odd : Odd (Fintype.card I)) :
    (∑ x : Cube I, maj x) = 0 := by
  obtain ⟨m,hm⟩ := odd
  have neg (s : Finset I) : maj (bitsOn sᶜ) = -maj (bitsOn s) := by
    simp only [maj,wt_bitsOn,card_compl]
    split <;> split <;> norm_num <;> omega
  have a := Fintype.sum_bijective (fun s : Finset I => sᶜ)
    (Function.Involutive.bijective (fun s => compl_compl s))
    (fun s => maj (bitsOn sᶜ)) (fun s => maj (bitsOn s)) (fun _ => rfl)
  simp only [neg,sum_neg_distrib] at a
  rw [sum_bitsOn]
  linarith only [a]

theorem ball_card (odd : Odd (Fintype.card I)) :
    2 * (ball I).card = Fintype.card (Cube I) := by
  have h := maj_test (I := I) (fun _ => 1)
  simp only [mul_one,maj_vanishes odd,sum_const,nsmul_eq_mul,card_univ] at h
  have he : (2:ℝ) * (ball I).card = Fintype.card (Cube I) := sub_eq_zero.mp h.symm
  exact_mod_cast he

theorem coeff_maj_empty (odd : Odd (Fintype.card I)) :
    coeff (maj (I := I)) ∅ = 0 := by
  simp only [coeff,expect,uni,wal,prod_empty,mul_one,← mul_sum,maj_vanishes odd,mul_zero]

omit [Fintype I] in
private lemma wal_turn {a s : Finset I} {i : I} (hi : i ∈ a) (hs : i ∉ s) :
    wal a (bitsOn (insert i s)) = -wal a (bitsOn s) := by
  have e : (∏ j ∈ a.erase i, sg (bitsOn (insert i s) j)) =
      ∏ j ∈ a.erase i, sg (bitsOn s j) := by
    refine prod_congr rfl fun j hj => ?_
    have neq : j ≠ i := (mem_erase.mp hj).1
    simp [bitsOn,neq]
  unfold wal
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ (fun j => sg (bitsOn s j)) hi,e]
  simp [bitsOn,sg,hs]

private lemma wal_vanishes {a : Finset I} (ha : a.Nonempty) :
    (∑ x, wal a x) = 0 := by
  obtain ⟨i,hi⟩ := ha
  rw [paired_sum (wal a) i]
  refine sum_eq_zero fun s hs => ?_
  have k : i ∉ s := fun m => notMem_erase i univ (mem_powerset.mp hs m)
  rw [wal_turn hi k,add_neg_cancel]

private lemma maj_step (odd : Odd (Fintype.card I)) (i : I) (s : Finset I)
    (hs : i ∉ s) :
    maj (bitsOn s) - maj (bitsOn (insert i s)) =
      if s.card = (Fintype.card I - 1)/2 then 2 else 0 := by
  obtain ⟨m,hm⟩ := odd
  simp only [maj,wt_bitsOn,card_insert_of_notMem hs]
  split <;> split <;> split <;> norm_num <;> omega

private def tiesAt (i : I) : Finset (Finset I) :=
  powersetCard ((Fintype.card I - 1)/2) (univ.erase i)

private lemma tiesAt_ne {i : I} {s : Finset I} (hs : s ∈ tiesAt i) : i ∉ s :=
  fun h => notMem_erase i univ ((mem_powersetCard.mp hs).1 h)

private lemma maj_raw (odd : Odd (Fintype.card I)) {a : Finset I} {i : I} (hi : i ∈ a) :
    (∑ x, maj x * wal a x) = 2 * ∑ s ∈ tiesAt i, wal a (bitsOn s) := by
  have ht : tiesAt i = (univ.erase i).powerset.filter
      (fun s => s.card = (Fintype.card I - 1)/2) := by
    ext s
    simp [tiesAt]
  rw [paired_sum (fun x => maj x * wal a x) i,ht,sum_filter,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have k : i ∉ s := fun m => notMem_erase i univ (mem_powerset.mp hs m)
  rw [wal_turn hi k,mul_neg,← sub_eq_add_neg,← sub_mul,maj_step odd i s k]
  split <;> simp

private lemma norm_cube (_i : I) :
    (Fintype.card (Cube I) : ℝ)⁻¹ * 2 = ((2:ℝ)^(Fintype.card I - 1))⁻¹ := by
  have h : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨_i⟩
  have e : Fintype.card (Cube I) = 2^(Fintype.card I - 1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel h]
    simp [Cube,F,ZMod.card]
  rw [e,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_inv]
  ring

private lemma coeff_maj_sum (odd : Odd (Fintype.card I)) {a : Finset I} {i : I} (hi : i ∈ a) :
    coeff maj a = (∑ s ∈ tiesAt i, wal a (bitsOn s)) / 2^(Fintype.card I - 1) := by
  simp only [coeff,expect,uni,← mul_sum]
  rw [maj_raw odd hi,← mul_assoc,norm_cube i,div_eq_mul_inv]
  ring

private lemma tiesAt_card (i : I) : (tiesAt i).card =
    Nat.choose (Fintype.card I - 1) ((Fintype.card I - 1)/2) := by
  rw [tiesAt,card_powersetCard,card_erase_of_mem (mem_univ i),card_univ]

theorem coeff_maj_singleton (odd : Odd (Fintype.card I)) (i : I) :
    coeff (maj (I := I)) {i} = tie (Fintype.card I) := by
  rw [coeff_maj_sum odd (mem_singleton_self i)]
  have e : (∑ s ∈ tiesAt i, wal {i} (bitsOn s)) = ∑ _s ∈ tiesAt i, (1:ℝ) := by
    refine sum_congr rfl fun s hs => ?_
    simp [wal,sg,bitsOn,tiesAt_ne hs]
  rw [e,sum_const,nsmul_eq_mul,mul_one,tiesAt_card]
  rfl

omit [Fintype I] [DecidableEq I] in
private lemma wal_modulus (s : Finset I) (x : Cube I) : |wal s x| = 1 := by
  rw [wal, Finset.abs_prod]
  refine prod_eq_one fun i _ => ?_
  unfold sg
  split <;> simp

theorem abs_coeff_maj (odd : Odd (Fintype.card I)) {s : Finset I} (hs : s.Nonempty) :
    |coeff (maj (I := I)) s| ≤ tie (Fintype.card I) := by
  obtain ⟨i,hi⟩ := hs
  rw [coeff_maj_sum odd hi, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^(Fintype.card I-1))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp [wal_modulus,tiesAt_card]

private lemma expect_on {A : Finset (Cube I)} (h : A.Nonempty) (g : Cube I → ℝ) :
    expect (unifOn h) g = (A.card:ℝ)⁻¹ * ∑ x ∈ A, g x := by
  let : Nonempty A := h.to_subtype
  have e := Sharp.FB.pushed_expectation (fun x : A => (x:Cube I)) (uni A).p g
  apply e.trans
  simp only [uni, Fintype.card_coe, ← mul_sum]
  rw [sum_coe_sort]

theorem fourier_ball (odd : Odd (Fintype.card I)) (h : (ball I).Nonempty)
    {s : Finset I} (hs : s.Nonempty) :
    fourier (unifOn h) s = coeff maj s := by
  have size : (2:ℝ) * (ball I).card = Fintype.card (Cube I) := by exact_mod_cast ball_card odd
  rw [fourier, expect_on]
  simp only [coeff,expect,uni,← mul_sum,maj_test,wal_vanishes hs,sub_zero,← size]
  rw [mul_inv]
  ring

#print axioms ball_card
#print axioms coeff_maj_empty
#print axioms coeff_maj_singleton
#print axioms abs_coeff_maj
#print axioms fourier_ball

end Dense50.Lower
