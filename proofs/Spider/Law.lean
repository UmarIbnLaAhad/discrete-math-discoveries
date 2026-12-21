import Spider.Graph
import Spider.Payoff

namespace Spider
open Finset
open scoped Classical
noncomputable section

variable {k : ℕ}

lemma web_arm (a : State k) (pos : 0 < mass a) (i : Fin k) (r : ℕ) :
    elect (web k) (nodes a) (some (i,r)) = race a i (hit (r+1)) := by
  induction a using state_induction with
  | base a h =>
    obtain ⟨j,hj,one⟩ := unique_arm pos h
    rw [race_stop h]
    by_cases e : i = j
    · subst j
      rw [single_nodes one]
      change elect (web k) (seg (ray i) (a i)) (ray i (r+1)) = _
      rw [(ray_chain i).law]
      simp [hit,hj.ne']
    · rw [one _ e,hit_zero,elect_out _ (by simp [one i e])]
  | step a h ih =>
    rw [web_step h,race_step h]
    congr 1
    exact sum_congr rfl (fun j hj => ih j hj (by have := mass_cut hj;have := active_le_mass a;omega))

lemma web_center (a : State k) (pos : 0 < mass a) :
    elect (web k) (nodes a) none = ∑ i, race a i (hit 0) := by
  induction a using state_induction with
  | base a h =>
    obtain ⟨j,hj,one⟩ := unique_arm pos h
    rw [sum_eq_single_of_mem j (mem_univ j),single_nodes one]
    · change elect (web k) (seg (ray j) (a j)) (ray j 0) = _
      rw [(ray_chain j).law,race_stop h]
      simp [hit,hj.ne']
    · intro i _ ne
      rw [race_stop h,one i ne,hit_zero]
  | step a h ih =>
    rw [web_step h]
    have eq (j) (hj : j ∈ active a) :=
      ih j hj (by have := mass_cut hj; have := active_le_mass a; omega)
    rw [sum_congr rfl eq,sum_comm]
    simp_rw [race_step h _ (hit 0),div_eq_mul_inv,←sum_mul]

lemma full_mass (k l : ℕ) : mass (full k l) = k*l := by simp [mass,full]

lemma collision_bound (a : State k) (pos : 0 < mass a) (d : ℚ) (nd : 0 ≤ d)
    (bound : ∀ (i : Fin k) (r : ℕ), race a i (hit r) ≤ d) :
    collision (web k) (nodes a) ≤ ((k:ℚ)*d)^2+d := by
  let S := nodes a
  let P := elect (web k) S
  have nn (x) : 0 ≤ P x := elect_nn _ _ _
  have root : P none ≤ (k:ℚ)*d := by
    change elect (web k) (nodes a) none ≤ _
    rw [web_center a pos]
    have h := sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => bound i 0)
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h
    exact h
  have rest : ∀ x ∈ S.erase none, P x ^ 2 ≤ d * P x := by
    rintro (_|⟨i,r⟩) h
    · exact ((mem_erase.mp h).1 rfl).elim
    have ub : P (some (i,r)) ≤ d := by
      change elect (web k) (nodes a) _ ≤ _
      rw [web_arm a pos]
      exact bound i (r+1)
    rw [sq]
    exact mul_le_mul_of_nonneg_right ub (nn _)
  have s := sum_le_sum rest
  rw [←mul_sum] at s
  have mass_le : ∑ x ∈ S.erase none, P x ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun x _ _ => nn x)).trans (elect_sum_le _ _)
  have b := s.trans (mul_le_mul_of_nonneg_left mass_le nd)
  change ∑ x ∈ S, (P x)^2 ≤ _
  rw [← add_sum_erase _ _ (show none ∈ S from center_mem a)]
  have e := mul_self_le_mul_self (nn _) root
  rw [←sq,←sq] at e
  rw [mul_one] at b
  exact add_le_add e b

lemma spider_upper :
    collision (web K) (nodes (full K L)) ≤ (459:ℚ)/10000000000000000 := by
  have pos : 0 < mass (full K L) := by rw [full_mass];decide
  exact (collision_bound _ pos _ (by norm_num) hit_bound).trans (by unfold K;norm_num)

end
end Spider
