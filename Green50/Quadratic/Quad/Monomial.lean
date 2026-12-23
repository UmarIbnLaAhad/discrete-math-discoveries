module
public import Quad.CycleDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public noncomputable section
open Finset
namespace Quad.Cycle
variable {r n t : ℕ}

def indVec (S : Finset (Fin r)) : Vec r := fun i => if i ∈ S then 1 else 0

theorem mono_at (S T : Finset (Fin r)) :
    mono (indVec S) T = if T ⊆ S then (1 : F) else 0 := by
  unfold mono indVec
  rw [prod_boole]
  split <;> split <;> first | rfl | contradiction

private theorem mono_kill {S T : Finset (Fin r)} (hlt : T.card < S.card) :
    ∑ U ∈ S.powerset, mono (indVec U) T = 0 := by
  have h : ¬S ⊆ T := fun hst => Nat.not_le_of_lt hlt (card_le_card hst)
  obtain ⟨i,hi,hit⟩ := not_subset.mp h
  have he (U : Finset (Fin r)) : mono (indVec (insert i U)) T = mono (indVec U) T := by
    have hiff : T ⊆ insert i U ↔ T ⊆ U := by
      refine ⟨fun h' j hj => ?_,fun h' => h'.trans (subset_insert i U)⟩
      rcases mem_insert.mp (h' hj) with heq|hj'
      · exact (hit (heq ▸ hj)).elim
      · exact hj'
    simp only [mono_at,hiff]
  rw [← insert_erase hi,sum_powerset_insert (notMem_erase i S)]
  simp_rw [he]
  exact twice _

private theorem mono_pick (S T : Blocks r n) :
    ∑ U ∈ S.val.powerset, mono (indVec U) T.val = if T = S then 1 else 0 := by
  by_cases he : T = S
  · subst T
    rw [ite_eq_left rfl,sum_eq_single S.val]
    · rw [mono_at,ite_eq_left (Subset.refl _)]
    · intro U hU hn
      rw [mono_at,ite_eq_right (fun h' => hn (Subset.antisymm (mem_powerset.mp hU) h'))]
    · exact fun h => (h (mem_powerset.mpr (Subset.refl _))).elim
  rw [ite_eq_right he]
  apply sum_eq_zero
  intro U hU
  rw [mono_at]
  refine ite_eq_right (fun h' => he (Subtype.ext (eq_of_subset_of_card_le
    (h'.trans (mem_powerset.mp hU)) ?_)))
  rw [S.property,T.property]

private theorem mono_times (x : Vec r) (T : Finset (Fin r)) (i : Fin r) :
    x i * mono x T = mono x (insert i T) := by
  by_cases h : i ∈ T
  · rw [insert_eq_of_mem h,mono,← mul_prod_erase _ _ h,← mul_assoc,square]
  · rw [mono,mono,prod_insert h]

/-- Extract a single squarefree coefficient of order 2t+1 by summing
over all subsets of its support. The terms of order at most t+1 die. -/
theorem mono_separate (ht : 1 ≤ t) (a : Blocks r (2*t+1) → F) (b : Blocks r t → Vec r)
    (h : ∀ x : Vec r, (∑ J, a J * mono x J.val) =
      dot x (∑ T, mono x T.val • b T)) : a = 0 := by
  funext S
  have hh := sum_congr (s₁:=S.val.powerset) rfl (fun U _ => h (indVec U))
  have left : (∑ U ∈ S.val.powerset, ∑ J, a J * mono (indVec U) J.val) = a S := by
    rw [sum_comm]
    simp_rw [← mul_sum,mono_pick S]
    simp
  rw [left] at hh
  rw [hh]
  unfold dot
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have hlin (x : Vec r) :
      x i * (∑ T, mono x T.val • b T : Vec r) i =
        ∑ T, (x i * mono x T.val) * b T i := by
    unfold Vec at *
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]
  simp_rw [hlin]
  rw [sum_comm]
  apply sum_eq_zero
  intro T _
  simp_rw [mono_times,← sum_mul]
  have hsize : (insert i T.val).card < S.val.card := by
    have h₁ := card_insert_le i T.val
    rw [T.property] at h₁
    rw [S.property]
    omega
  rw [mono_kill hsize,zero_mul]

end Quad.Cycle
#print axioms Quad.Cycle.mono_separate
