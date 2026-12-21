import Ding.Count
import Ding.Regular

/-!
Answer to Yubo Ding, arXiv:2612.29266v1, §7, Question 1.
The conjectured non-regularity fails. The exact binary Parikh-vector
complexity has a finite-dimensional rational 2-kernel span.
-/
namespace Ding

theorem nu_regular : Regular 2 (fun n => (abelian nu n : ℚ)) := by
  let V := kernelSpan 4 (fun n => (plus.top n : ℚ))
  let W := kernelSpan 4 (fun n => (minus.top n : ℚ))
  let one : SeqQ := fun _ => 1
  let C := Submodule.span ℚ ({one} : Set SeqQ)
  have : FiniteDimensional ℚ V := plus.regular_four
  have : FiniteDimensional ℚ W := minus.regular_four
  have : FiniteDimensional ℚ C := FiniteDimensional.span_of_finite ℚ (by simp)
  apply four_to_two
  apply regular_of_le 4 _ ((V ⊔ W) ⊔ C)
  intro e r hr
  have hx := mem_kernel 4 (fun n => (plus.top n : ℚ)) e r hr
  have hy := mem_kernel 4 (fun n => (minus.top n : ℚ)) e r hr
  have hc : one ∈ C := Submodule.subset_span (by simp)
  refine Submodule.mem_sup.mpr ⟨_, Submodule.mem_sup.mpr
    ⟨_,V.smul_mem (1/12:ℚ) hx, _,W.smul_mem (1/12:ℚ) hy,rfl⟩,one,hc,?_⟩
  funext n
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one]
  have eq : 12 * (abelian nu (4^e*n+r) : ℚ) =
      (plus.top (4^e*n+r) : ℚ) + (minus.top (4^e*n+r) : ℚ) + 12 := by
    exact_mod_cast abelian_formula (4^e*n+r)
  linarith only [eq]

/-- The initial conditions and recurrence alone determine a word
whose abelian complexity is 2-regular. -/
theorem answer : (∃ u, Rule u) ∧
    ∀ u : ℕ → ℕ, Rule u → Regular 2 (fun n => (abelian u n : ℚ)) := by
  refine ⟨⟨nu,nu_rule⟩,?_⟩
  intro u hu
  rw [rule_unique hu]
  exact nu_regular

#print axioms answer
end Ding
