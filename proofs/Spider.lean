import Spider.Distance

/-!
Counterexample to Evan Drake's MathOverflow 519876 conjecture at distance one.
K arms of L edges each, compared to the path with K * L edges.
Both probabilities are obtained from the recursive uniform leaf law elect.
-/
namespace Spider
open Finset
open scoped Classical

abbrev arms := full K L
abbrev line := full 1 (K*L)

theorem collision_reversed :
    collision (web K) (nodes arms) < collision (web 1) (nodes line) :=
  lt_of_le_of_lt spider_upper (lt_of_lt_of_le (by norm_num)
    (path_lower (K*L) (by decide)))

theorem answer :
    (finiteWeb arms).IsTree ∧ (finiteWeb line).IsTree ∧
    (nodes arms).card = K*L+1 ∧ (nodes line).card = K*L+1 ∧ 4 ≤ K*L+1 ∧
    ((nodes arms).filter (fun v => (web K).Adj none v)).card > 2 ∧
    nodes line = seg (ray (0:Fin 1)) (K*L) ∧ Chain (web 1) (ray (0:Fin 1)) ∧
    distOne (web 1) (nodes line) < distOne (web K) (nodes arms) := by
  refine ⟨web_tree _, web_tree _, full_order _ _, ?_, by decide, ?_,
    one_arm _,ray_chain _,?_⟩
  · rw [full_order,one_mul]
  · rw [full_deg _ _ Lpos]
    decide
  · have left := complement _ _ (elect_total line (by rw [full_mass];decide))
    have right := complement _ _ (elect_total arms (by rw [full_mass];decide))
    linarith only [left,right,collision_reversed]

#print axioms answer
end Spider
