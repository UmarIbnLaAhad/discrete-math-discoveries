module

public import Quad.AdaptedBase
import Mathlib.Order.Prod.Lex.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

open Module
open scoped Classical
namespace Quad

variable {I K : Type} [Fintype I] [Field K]

/-!
The two indices use their own orders. Ties in each order are broken by
the same arbitrary enumeration. For each pivot in the first order we
minimise the pivot in the second order by elimination.
-/

private def flagKey (f : I → ℝ) (i : I) : ℝ ×ₗ Fin (Fintype.card I) :=
  toLex (f i, Fintype.equivFin I i)

private lemma flagKey_injective (f : I → ℝ) : Function.Injective (flagKey f) := by
  intro i j e
  exact (Fintype.equivFin I).injective (congrArg Prod.snd (toLex.injective e))

private def Pivot (e : Basis I K (I → K)) (f : I → ℝ) (i : I) (x : I → K) : Prop :=
  e.coord i x ≠ 0 ∧ ∀ j, e.coord j x ≠ 0 → flagKey f j ≤ flagKey f i

private lemma pivot_exists (e : Basis I K (I → K)) (f : I → ℝ)
    (x : I → K) (hx : x ≠ 0) : ∃ i, Pivot e f i x := by
  let S := Finset.univ.filter (fun i => e.coord i x ≠ 0)
  have hS : S.Nonempty := by
    by_contra h
    apply hx
    apply e.repr.injective
    rw [map_zero]
    ext i
    change e.coord i x = 0
    by_contra hn
    exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
  obtain ⟨i,hi,m⟩ := S.exists_max_image (flagKey f) hS
  exact ⟨i,(Finset.mem_filter.mp hi).2,
    fun j hj => m j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

private lemma pivot_nonzero {e : Basis I K (I → K)} {f : I → ℝ}
    {i : I} {x : I → K} (h : Pivot e f i x) : x ≠ 0 := by
  intro hx
  exact h.1 (by rw [hx,map_zero])

private lemma pivot_self (e : Basis I K (I → K)) (f : I → ℝ) (i : I) :
    Pivot e f i (e i) := by
  refine ⟨by simp [Basis.coord_apply],?_⟩
  intro j h
  by_cases hv : i=j
  · rw [hv]
  · simp [Basis.coord_apply,hv] at h

private lemma pivot_min (e e' : Basis I K (I → K)) (f f' : I → ℝ) (i : I) :
    ∃ (x : I → K) (j : I), Pivot e f i x ∧ Pivot e' f' j x ∧
      ∀ y l, Pivot e f i y → Pivot e' f' l y → flagKey f' j ≤ flagKey f' l := by
  let T := Finset.univ.filter (fun j => ∃ x, Pivot e f i x ∧ Pivot e' f' j x)
  have hT : T.Nonempty := by
    have hi := pivot_self e f i
    obtain ⟨j,hj⟩ := pivot_exists e' f' _ (pivot_nonzero hi)
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e i,hi,hj⟩⟩
  obtain ⟨j,hj,hmin⟩ := T.exists_min_image (flagKey f') hT
  obtain ⟨x,hx,hx'⟩ := (Finset.mem_filter.mp hj).2
  exact ⟨x,j,hx,hx',fun y l h h' => hmin l (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,y,h,h'⟩)⟩

private lemma pivot_zero {e : Basis I K (I → K)} {f : I → ℝ}
    {i : I} {x : I → K} (h : Pivot e f i x)
    {j : I} (hlt : flagKey f i < flagKey f j) : e.coord j x = 0 := by
  by_contra he
  exact hlt.not_ge (h.2 j he)

/-- The smaller first pivot can be subtracted without changing the larger.
If the second pivots agreed, this would reduce the second pivot strictly. -/
private lemma pivot_injective {e e' : Basis I K (I → K)} {f f' : I → ℝ}
    {w : I → I → K} {p : I → I}
    (hw : ∀ i, Pivot e f i (w i) ∧ Pivot e' f' (p i) (w i) ∧
      ∀ y l, Pivot e f i y → Pivot e' f' l y → flagKey f' (p i) ≤ flagKey f' l) :
    Function.Injective p := by
  have ne (i j : I) (lt : flagKey f i < flagKey f j) : p i ≠ p j := by
    intro eq
    have a := (hw i).1
    have b := (hw j).1
    have a' := (hw i).2.1
    have b' := (hw j).2.1
    rw [eq] at a'
    let c := e'.coord (p j) (w j) / e'.coord (p j) (w i)
    let y := w j - c • w i
    have hy : Pivot e f j y := by
      constructor
      · simpa only [y,map_sub,map_smul,pivot_zero a lt,smul_zero,sub_zero] using b.1
      · intro l h
        by_contra! hlt
        apply h
        rw [show y = w j - c • w i from rfl,map_sub,map_smul,
          pivot_zero a (lt.trans hlt),pivot_zero b hlt,smul_zero,sub_zero]
    obtain ⟨l,hl⟩ := pivot_exists e' f' y (pivot_nonzero hy)
    have low := (hw j).2.2 y l hy hl
    apply hl.1
    rcases low.eq_or_lt with he | he
    · have same := flagKey_injective f' he
      rw [← same]
      simp only [y,c,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ a'.1,sub_self]
    · simp only [y,map_sub,map_smul,pivot_zero a' he,pivot_zero b' he,smul_zero,sub_zero]
  intro i j eq
  rcases lt_trichotomy (flagKey f i) (flagKey f j) with h|h|h
  · exact False.elim (ne i j h eq)
  · exact flagKey_injective f h
  · exact False.elim (ne j i h eq.symm)

private lemma pivot_independent {e : Basis I K (I → K)} {f : I → ℝ} {w : I → I → K}
    (hw : ∀ i, Pivot e f i (w i)) : LinearIndependent K w := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hn
  let S := Finset.univ.filter (fun j => g j ≠ 0)
  have hS : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
  obtain ⟨j,hj,high⟩ := S.exists_max_image (flagKey f) hS
  have h0 := congrArg (e.coord j) hg
  rw [map_sum,Finset.sum_eq_single j] at h0
  · rw [map_smul,smul_eq_mul,map_zero] at h0
    exact mul_ne_zero (Finset.mem_filter.mp hj).2 (hw j).1 h0
  · intro k _ ne
    by_cases hk : g k = 0
    · simp [hk]
    have ht : flagKey f k < flagKey f j :=
      lt_of_le_of_ne (high k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩))
        (fun h => ne (flagKey_injective f h))
    rw [map_smul,pivot_zero (hw k) ht,smul_zero]
  · simp

private lemma pivot_cut (e v : Basis I K (I → K)) (f : I → ℝ) (p : Equiv.Perm I)
    (hv : ∀ i, Pivot e f (p i) (v i)) (t : ℝ) : cut v (f ∘ p) t = cut e f t := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    apply e.mem_span_image.mpr
    intro j hj
    have hki := (hv i).2 j (Finsupp.mem_support_iff.mp hj)
    have hle : f j ≤ f (p i) := Prod.Lex.monotone_fst _ _ hki
    exact hle.trans_lt hi
  · let S := {i | (f ∘ p) i < t}
    let T := {i | f i < t}
    let σ : S ≃ T := p.subtypeEquiv (fun _ => Iff.rfl)
    have hl : LinearIndependent K (fun i : S => v i.val) :=
      v.linearIndependent.comp _ Subtype.coe_injective
    have hr : LinearIndependent K (fun i : T => e i.val) :=
      e.linearIndependent.comp _ Subtype.coe_injective
    unfold cut
    rw [Set.image_eq_range,Set.image_eq_range]
    exact (finrank_span_eq_card hl).trans ((Fintype.card_congr σ).trans
      (finrank_span_eq_card hr).symm)

/-- Every pair of weighted flags has a common basis. The first ordering is
kept, and the second permutation is determined by the minimal pivots. -/
theorem common_cut (e e' : Basis I K (I → K)) (f f' : I → ℝ) :
    ∃ v : Basis I K (I → K), ∃ p q : Equiv.Perm I,
      (∀ t, cut v (f ∘ p) t = cut e f t) ∧ ∀ t, cut v (f' ∘ q) t = cut e' f' t := by
  choose w p hw using pivot_min e e' f f'
  have inj := pivot_injective hw
  let σ := Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩
  have li := pivot_independent (fun i => (hw i).1)
  have top : Submodule.span K (Set.range w) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card li,finrank_pi])
  let v := Basis.mk li top.ge
  have h (i : I) : v i = w i := Basis.mk_apply _ _ _
  refine ⟨v,Equiv.refl I,σ,?_,?_⟩
  · apply pivot_cut
    intro i
    rw [h]
    exact (hw i).1
  · apply pivot_cut
    intro i
    rw [h]
    exact (hw i).2.1

end Quad

#print axioms Quad.common_cut
