module
public import Quad.AdaptedBase

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public noncomputable section
open Finset Module
namespace Quad
namespace Descent

variable {I J : Type} [Fintype I] [Fintype J]
  {K : Type} [Field K] [Algebra F K]
variable {X Y : Type}

/-- Layer comparison for two finite lists. Matches their maxima and proceeds
on the shorter lists, avoiding a limiting integration argument. -/
private theorem level_total [DecidableEq X] [DecidableEq Y]
    (f : X → ℝ) (g : Y → ℝ) (S : Finset X) (T : Finset Y)
    (nonneg : ∀ y ∈ T, 0 ≤ g y)
    (levels : ∀ t : ℝ, 0 < t → #{x ∈ S | t < f x} ≤ #{y ∈ T | t ≤ g y}) :
    ∑ x ∈ S, f x ≤ ∑ y ∈ T, g y := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨x,hx,mx⟩ := S.exists_max_image f hs
      by_cases pos : 0 < f x
      · have top : ∀ t : ℝ, 0 < t → t < f x → ∃ y ∈ T, t ≤ g y := by
          intro t ht h
          have hin : (S.filter (fun i => t < f i)).Nonempty := ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
          obtain ⟨y,hy⟩ := card_pos.mp ((card_pos.mpr hin).trans_le (levels t ht))
          exact ⟨y,mem_filter.mp hy⟩
        obtain ⟨u,hu,_⟩ := top (f x/2) (by linarith) (by linarith)
        obtain ⟨y,hy,my⟩ := T.exists_max_image g ⟨u,hu⟩
        have hxy : f x ≤ g y := by
          by_contra! lt
          obtain ⟨t,h₁,h₂⟩ := exists_between lt
          obtain ⟨z,hz,hz'⟩ := top t ((nonneg y hy).trans_lt h₁) h₂
          exact h₁.not_ge (hz'.trans (my z hz))
        have step : ∀ t : ℝ, 0 < t →
            #{i ∈ S.erase x | t < f i} ≤ #{j ∈ T.erase y | t ≤ g j} := by
          intro t ht
          by_cases h : t < f x
          · rw [filter_erase,filter_erase,
              card_erase_of_mem (mem_filter.mpr ⟨hx,h⟩),
              card_erase_of_mem (mem_filter.mpr ⟨hy,h.le.trans hxy⟩)]
            exact Nat.sub_le_sub_right (levels t ht) 1
          · have hzero : {i ∈ S.erase x | t < f i} = ∅ := by
              apply eq_empty_of_forall_notMem
              intro i hi
              have h' := mem_filter.mp hi
              exact h (h'.2.trans_le (mx i (mem_of_mem_erase h'.1)))
            rw [hzero,card_empty]
            exact Nat.zero_le _
        have le := ih _ (erase_ssubset hx) (T.erase y)
          (fun j hj => nonneg j (mem_of_mem_erase hj)) step
        rw [← sum_erase_add S f hx,← sum_erase_add T g hy]
        exact add_le_add le hxy
      · exact le_trans (sum_nonpos (fun i hi => (mx i hi).trans (le_of_not_gt pos)))
          (sum_nonneg nonneg)
    · rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
      exact sum_nonneg nonneg


/-- A purely finite threshold choice. Strictness on both selected
spaces allows use of the strict weight constraint in the tensor. -/
theorem threshold (f : I → ℝ) (g : J → ℝ) (hg : ∀ j, 0 ≤ g j)
    (budget : 12 * (∑ i, f i) + 2 * (∑ j, g j) < 12 * Fintype.card I) :
    ∃ t : ℝ, #{j | ¬ g j < (1-t)/2} < 12 * #{i | f i < t} := by
  classical
  by_contra! h
  let u (p : I × Fin 12) := 1 - f p.1
  let v (j : J) := 2 * g j
  have lev (s : ℝ) (_hs : 0 < s) :
      #{p | s < u p} ≤ #{j | s ≤ v j} := by
    have eq : (univ.filter fun p => s < u p) =
        (univ.filter (fun i => f i < 1-s)) ×ˢ (univ : Finset (Fin 12)) := by
      ext p
      simp only [mem_product,mem_univ,mem_filter,true_and,and_true,u]
      constructor <;> intro a <;> linarith only [a]
    have sq : (univ.filter fun j => s ≤ v j) =
        (univ.filter fun j => ¬g j < (1-(1-s))/2) := by
      ext j
      simp only [mem_univ,mem_filter,true_and,v,not_lt]
      constructor <;> intro a <;> linarith only [a]
    rw [eq,sq,card_product,card_univ,Fintype.card_fin,Nat.mul_comm]
    simpa only [not_lt] using h (1-s)
  have c := level_total u v univ univ (fun j _ => mul_nonneg (by norm_num) (hg j)) lev
  rw [Fintype.sum_prod_type] at c
  simp only [u,v,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum,sum_sub_distrib,mul_one] at c
  norm_num at c
  linarith only [budget,c]

omit [Algebra F K] in
theorem dim_cut (e : Basis I K (I → K)) (f : I → ℝ) (t : ℝ) :
    finrank K (cut e f t) = #{i | f i < t} := by
  classical
  unfold cut
  rw [finrank_span_set_eq_ncard ((e.linearIndepOn _).id_image),
    Set.ncard_image_of_injective _ e.injective, ← Set.fintypeCard_eq_ncard, Fintype.card_subtype]
  simp

omit [Algebra F K] in
theorem cod_cut (e : Basis I K (I → K)) (f : I → ℝ) (t : ℝ) :
    cod (cut e f t) = #{i | ¬ f i < t} := by
  have h := Submodule.finrank_quotient_add_finrank (cut e f t)
  rw [dim_cut,Module.finrank_pi] at h
  have h' := card_filter_add_card_filter_not (s:=univ) (fun i => f i < t)
  rw [card_univ] at h'
  unfold cod
  omega

end Descent
end Quad

#print axioms Quad.Descent.threshold
