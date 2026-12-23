module
public import Quad.Ext
set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
namespace Quad.Ext
open Finset
variable {I J R S : Type} [Fintype I] [LinearOrder J] [CommRing R] [CommRing S]

theorem up_zero (i : J) : up i (0 : E J R) = 0 := by funext T; simp [up]

theorem up_add (i : J) (z w : E J R) :
    up i (z+w) = up i z + up i w := by
  funext T
  simp only [up,Pi.add_apply]
  split <;> simp

theorem up_smul (i : J) (c : R) (z : E J R) :
    up i (c • z) = c • up i z := by
  funext T
  simp only [up,Pi.smul_apply]
  split <;> simp

theorem up_sum {α : Type} (i : J) (s : Finset α) (v : α → E J R) :
    up i (∑ a ∈ s, v a) = ∑ a ∈ s, up i (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [up_zero]
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,up_add,ih]

theorem up_sq (i : J) (z : E J R) : up i (up i z) = 0 := by funext T; simp [up]

theorem up_comm (i j : J) (z : E J R) : up i (up j z) = up j (up i z) := by
  by_cases hij : i = j
  · rw [hij]
  funext T
  by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;>
    simp [up,hi,hj,hij,Ne.symm hij,Finset.erase_right_comm]

theorem up_small (i : J) {z : E J R} {k : ℕ} (h : small k z) :
    small (k+1) (up i z) := by
  intro T hT
  unfold up
  split
  next hi => exact h _ (by rw [card_erase_of_mem hi]; omega)
  next => rfl

variable [Fintype J]

theorem step_zero (M : J → J → R) : step M 0 = 0 := by
  simp [step,up_zero]

theorem step_add (M : J → J → R) (z w : E J R) :
    step M (z+w) = step M z + step M w := by
  simp only [step,up_add,smul_add,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem step_smul (M : J → J → R) (c : R) (z : E J R) :
    step M (c • z) = c • step M z := by
  simp only [step,up_smul,Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split
  · exact smul_comm _ _ _
  · simp

theorem step_sum {α : Type} (M : J → J → R) (s : Finset α) (v : α → E J R) :
    step M (∑ a ∈ s, v a) = ∑ a ∈ s, step M (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [step_zero]
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,step_add,ih]

theorem up_step (i : J) (M : J → J → R) (z : E J R) :
    up i (step M z) = step M (up i z) := by
  unfold step
  simp only [up_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  split
  · rw [up_smul,up_comm i j,up_comm i k]
  · exact up_zero i

theorem step_comm (M N : J → J → R) (z : E J R) :
    step M (step N z) = step N (step M z) := by
  conv_lhs => arg 2; unfold step
  conv_rhs => rw [step]
  simp only [step_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split
  · rw [step_smul,up_step,up_step]
  · exact step_zero _

theorem step_small (M : J → J → R) {z : E J R} {k : ℕ} (h : small k z) :
    small (k+2) (step M z) := by
  intro T hT
  unfold step
  simp only [E,Finset.sum_apply]
  refine sum_eq_zero (fun i _ => sum_eq_zero fun j _ => ?_)
  split
  · rw [Pi.smul_apply,up_small i (up_small j h) T hT,smul_zero]
  · rfl

theorem step_map (f : R →+* S) (M : J → J → R) (z : E J R) :
    (fun t => f (step M z t)) = step (fun i j => f (M i j)) (fun t => f (z t)) := by
  funext T
  unfold step
  simp only [E,Finset.sum_apply,map_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · simp only [Pi.smul_apply,smul_eq_mul,map_mul,up]
    split_ifs <;> simp
  · exact map_zero f

theorem step_add_matrix (M N : J → J → R) (z : E J R) :
    step (M+N) z = step M z + step N z := by
  simp only [step,Pi.add_apply,add_smul,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split <;> simp

private theorem step_single (i j : J) (c : R) (z : E J R) :
    step (Pi.single i (Pi.single j c)) z =
      if i<j then c • up i (up j z) else 0 := by
  unfold step
  rw [sum_eq_single i]
  · rw [sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  · intro k _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem step_sq [CharP R 2] (M : J → J → R) (z : E J R) :
    step M (step M z) = 0 := by
  let T : (J → J → R) →+ E J R := {
    toFun N := step N (step N z)
    map_zero' := by simp [step]
    map_add' A B := by
      change step (A+B) (step (A+B) z) = step A (step A z) + step B (step B z)
      rw [step_add_matrix, step_add_matrix, step_add, step_add, step_comm B A]
      have hz : step A (step B z) + step A (step B z) = 0 := by
        funext i
        have h0 : (2:R) = 0 := by simpa using CharP.cast_eq_zero R 2
        rw [Pi.add_apply,← two_mul,h0,zero_mul]
        rfl
      rw [add_assoc,← add_assoc (step A (step B z)),hz,zero_add] }
  have hm : M = ∑ i, ∑ j, Pi.single i (Pi.single j (M i j)) := by
    funext x y
    simp only [Finset.sum_apply, Pi.single_apply]
    rw [sum_eq_single x]
    · simp [Pi.single_apply]
    · intro u _ hu
      simp [Ne.symm hu]
    · simp
  change T M = 0
  rw [hm,map_sum]
  apply sum_eq_zero
  intro i _
  rw [map_sum]
  apply sum_eq_zero
  intro j _
  change step _ (step _ z) = _
  rw [step_single,step_single]
  split
  · rw [up_smul,up_smul,up_comm j i,up_sq,smul_zero,smul_zero]
  · rfl

end Quad.Ext
#print axioms Quad.Ext.step_sq
#print axioms Quad.Ext.step_map
