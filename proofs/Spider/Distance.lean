import Spider.Tree
import Spider.Law

namespace Spider
open Finset
open scoped Classical
noncomputable section

variable {k : ℕ} {α : Type} [DecidableEq α]

lemma path_mass {G : SimpleGraph α} {f : ℕ → α} (c : Chain G f) (m : ℕ) :
    ∑ x ∈ seg f m, elect G (seg f m) x = 1 := by
  change ∑ x ∈ (range (m+1)).image f, elect G (seg f m) x = 1
  rw [sum_image c.1.injOn]
  simp_rw [c.law]
  simp only [coin,div_eq_mul_inv,←sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,
    Nat.cast_ofNat]
  exact mul_inv_cancel₀ (by positivity)

lemma elect_total (a : State k) (pos : 0 < mass a) :
    ∑ x ∈ nodes a, elect (web k) (nodes a) x = 1 := by
  induction a using state_induction with
  | base a h =>
    obtain ⟨i,_,hi⟩ := unique_arm pos h
    rw [single_nodes hi]
    exact path_mass (ray_chain i) (a i)
  | step a h ih =>
    simp_rw [web_step h,div_eq_mul_inv,←sum_mul]
    rw [sum_comm]
    have b (j) (hj : j ∈ active a) :
        ∑ x ∈ nodes a, elect (web k) (nodes (cut a j)) x = 1 := by
      have t : tip a j ∈ nodes a := (node_mem _ _ _).mpr (by have := mem_active.mp hj;omega)
      have ne : tip a j ∉ nodes (cut a j) := by
        rw [←cut_nodes _ _ hj]
        exact notMem_erase _ _
      rw [←add_sum_erase _ _ t,elect_out _ ne,zero_add,cut_nodes _ _ hj]
      exact ih j hj (by have := active_le_mass a; have := mass_cut hj;omega)
    rw [sum_congr rfl b,sum_const,nsmul_eq_mul,mul_one,mul_inv_cancel₀]
    exact_mod_cast (show (active a).card ≠ 0 by omega)

/-- Two independent elections differ, equivalently the distance is at least one. -/
def distOne (G : SimpleGraph α) (S : Finset α) : ℚ :=
  ∑ x ∈ S, ∑ y ∈ S.erase x, elect G S x * elect G S y

theorem complement (G : SimpleGraph α) (S : Finset α) (sum : ∑ x ∈ S, elect G S x = 1) :
    distOne G S + collision G S = 1 := by
  unfold distOne collision
  rw [←sum_add_distrib]
  conv_rhs => rw [←sum]
  refine sum_congr rfl fun x hx => ?_
  rw [←mul_sum, sq,←mul_add,sum_erase_add _ _ hx, sum,mul_one]

lemma path_lower (m : ℕ) (hm : m = 100000000000000000000000000) :
    (5:ℚ)/100000000000000 ≤ collision (web 1) (nodes (full 1 m)) := by
  rw [one_arm, (ray_chain _).collision_eq]
  have lo : 0 ≤ central m := by unfold central; positivity
  have scale : (m:ℚ) = 100000000000000000000000000 := by exact_mod_cast hm
  have b := central_lower m (by omega)
  rw [scale] at b
  have solve (x : ℚ) (pos : 0 ≤ x) (ub : 1 ≤ 4 * 100000000000000000000000000 * x^2) :
      5 / 100000000000000 ≤ x := by
    by_contra! h
    have e := mul_self_lt_mul_self pos h
    nlinarith only [e,ub]
  exact solve _ lo b

lemma full_order (k l : ℕ) : (nodes (full k l)).card = k*l+1 := by
  rw [nodes_count,full_mass]

lemma full_deg (k l : ℕ) (h : 0 < l) :
    ((nodes (full k l)).filter (fun v => (web k).Adj none v)).card = k := by
  rw [root_degree]
  simp [active,full,h]

end
end Spider
