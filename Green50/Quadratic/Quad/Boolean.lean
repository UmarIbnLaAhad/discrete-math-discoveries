module

public import Quad.Ext
public import Quad.ExtBasic
public import Quad.BooleanTop

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

open Finset
namespace Quad.Ext
namespace Boolean

variable {I J : Type} [LinearOrder J]

/-- Values on the Boolean cube of the product of the selected zero indicators. -/
private def values (q : (J → F) → I → F) (s : Finset I) : E J F :=
  fun T => ∏ i ∈ s, (1 + q (point T) i)

private def leading (q : (J → F) → I → F) (s : Finset I) : E J F :=
  top (2*s.card) (values q s)

private theorem empty_ne (q : (J → F) → I → F) : leading q ∅ ≠ 0 := by
  intro he
  have h := congrFun he ∅
  simp [leading,top,coeff,values] at h

private theorem full_eq [Fintype I] (q : (J → F) → I → F) (h : ∀ x, q x ≠ 0) :
    leading q univ = 0 := by
  have hv : values q univ = 0 := by
    funext T
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (h (point T))
    have he : q (point T) i = 1 := (show ∀ a : F, a ≠ 0 → a = 1 by decide) _ hi
    exact prod_eq_zero (mem_univ i) (by rw [he,twice])
  funext T
  simp [leading,hv,top,coeff]

variable [Fintype J]

private theorem insert_head [DecidableEq I] (B : T3 I J) (ha : AltArray B)
    (q : (J → F) → I → F)
    (hp : ∀ x y i, q (x+y) i + q x i + q y i + q 0 i =
      ∑ j, ∑ k, x j * y k * B i j k)
    (i : I) (s : Finset I) (hi : i ∉ s)
    (h : Head (2*s.card) (values q s) (leading q s)) :
    Head (2*(insert i s).card) (values q (insert i s)) (step (B i) (leading q s)) := by
  have he : values q (insert i s) =
      fun T => (1 + q (point T) i) * values q s T := by
    funext T
    rw [values,prod_insert hi]
    rfl
  rw [he,card_insert_of_notMem hi,mul_add,mul_one]
  exact h.quad (B i) (ha.1 i) (ha.2 i) (fun x => q x i) (fun x y => hp x y i)

private theorem insert_leading [DecidableEq I] (B : T3 I J) (ha : AltArray B)
    (q : (J → F) → I → F)
    (hp : ∀ x y i, q (x+y) i + q x i + q y i + q 0 i =
      ∑ j, ∑ k, x j * y k * B i j k)
    (i : I) (s : Finset I) (hi : i ∉ s) :
    leading q (insert i s) = step (B i) (leading q s) := by
  have hh (u : Finset I) : Head (2*u.card) (values q u) (leading q u) := by
    induction u using Finset.induction_on with
    | empty =>
      have he : values q ∅ = 1 := by funext T; simp [values]
      rw [leading,he,card_empty,mul_zero]
      exact head_one
    | @insert j u hj ih => exact (insert_head B ha q hp j u hj ih).canonical
  exact (insert_head B ha q hp i s hi (hh s)).eq_top

variable [Fintype I]

/-- A longest nonzero top part is killed by every single exterior factor.
Absent factors are handled by maximality, present ones by square zero. -/
private theorem killed (B : T3 I J) (ha : AltArray B) (h : NoZero B) :
    ∃ k : ℕ, k < 2*Fintype.card I ∧
      ∃ z : E J F, small k z ∧ z ≠ 0 ∧ ∀ i, step (B i) z = 0 := by
  classical
  obtain ⟨q,hp,hn⟩ := h
  let good := univ.filter (fun s : Finset I => leading q s ≠ 0)
  have hne : good.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,empty_ne q⟩⟩
  obtain ⟨s,hs,hmax⟩ := good.exists_max_image Finset.card hne
  have hz := (mem_filter.mp hs).2
  have hlen : s.card < Fintype.card I := by
    apply lt_of_le_of_ne (card_le_univ _)
    intro he
    exact hz ((congrArg (leading q) (eq_univ_of_card s he)).trans (full_eq q hn))
  refine ⟨2*s.card,by omega,leading q s,top_small _ _,hz,?_⟩
  intro i
  by_cases hi : i ∈ s
  · have he := insert_leading B ha q hp i (s.erase i) (notMem_erase _ _)
    rw [insert_erase hi] at he
    rw [he,step_sq]
  rw [← insert_leading B ha q hp i s hi]
  by_contra he
  have h := hmax (insert i s) (mem_filter.mpr ⟨mem_univ _,he⟩)
  rw [card_insert_of_notMem hi] at h
  omega

private def by_matrix {R : Type} [CommRing R] (z : E J R) :
    (J → J → R) →ₗ[R] E J R where
  toFun M := step M z
  map_add' M N := step_add_matrix M N z
  map_smul' c M := by
    change step (c • M) z = c • step M z
    simp only [step,Finset.smul_sum,Pi.smul_apply,smul_eq_mul]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    split
    · exact mul_smul _ _ _
    · rw [smul_zero]

private theorem universal_cycle (B : T3 I J) (z : E J F) (h : ∀ i, step (B i) z = 0) :
    step (universal B) (fun T => MvPolynomial.C (z T)) = 0 := by
  let W : E J (MvPolynomial I F) := fun T => MvPolynomial.C (z T)
  let m (i : I) (j k : J) : MvPolynomial I F := MvPolynomial.C (B i j k)
  have hmat : universal B = ∑ i, (MvPolynomial.X i : MvPolynomial I F) • m i := by
    funext j k
    simp only [universal,matrix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      MvPolynomial.algebraMap_eq,m]
  change by_matrix W (universal B) = 0
  rw [hmat,map_sum]
  refine sum_eq_zero (fun i _ => ?_)
  rw [map_smul]
  have he : by_matrix W (m i) = 0 := by
    have hm := step_map (MvPolynomial.C : F →+* MvPolynomial I F) (B i) z
    rw [h i] at hm
    exact hm.symm.trans (by funext T; simp)
  rw [he,smul_zero]

private theorem not_boundary (B : T3 I J) (z : E J F) (hz : z ≠ 0) :
    ¬∃ w : E J (MvPolynomial I F), step (universal B) w = (fun T => MvPolynomial.C (z T)) := by
  rintro ⟨w,hw⟩
  have hm := step_map MvPolynomial.constantCoeff (universal B) w
  rw [hw] at hm
  apply hz
  simpa [universal,matrix,step] using hm

end Boolean

/-- A missing target for the simultaneous Boolean quadratics forces a
nonzero class in exterior degree strictly below twice the equation count. -/
theorem bad_of_no_zero {I J : Type} [Fintype I] [Fintype J] [LinearOrder J]
    (B : T3 I J) (ha : AltArray B) (h : NoZero B) :
    ∃ k : ℕ, k < 2 * Fintype.card I ∧ bad k (universal B) := by
  obtain ⟨k,hk,z,hs,hz,hkill⟩ := Boolean.killed B ha h
  refine ⟨k,hk,(fun T => MvPolynomial.C (z T)),?_,Boolean.universal_cycle B z hkill,
    Boolean.not_boundary B z hz⟩
  intro T ht
  change (MvPolynomial.C (z T) : MvPolynomial I F) = 0
  rw [hs T ht,map_zero]

end Quad.Ext

#print axioms Quad.Ext.bad_of_no_zero
