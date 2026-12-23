module
public import Quad.Ext
public import Quad.RankStepDegree
set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Module Finset
namespace Quad.Ext.RankStep
variable {J K : Type} [Fintype J] [LinearOrder J] [Field K]

variable [CharP K 2] {M : J → J → K}

/-- An upper bound for the ambient rank in terms of codimension and
degree measured along an adapted subspace. The implication is proved
without selecting a symplectic basis. -/
theorem rank_level (hd : ∀ i, M i i = 0) (hs : ∀ i j, M i j = M j i)
    {k : ℕ} {W : Submodule K (J → K)} (hW : Adapted M W)
    {z : E J K} (hz : Level W (k+1) z) (cycle : step M z = 0)
    (nonbd : ¬ ∃ y, step M y = z) :
    rankMat M ≤ cod W + 2*k := by
  induction k generalizing W z with
  | zero =>
    by_contra! hlt
    rw [mul_zero,add_zero] at hlt
    obtain ⟨v,hv,w,hw,ne⟩ := find_pair hW hlt
    obtain ⟨y,hy,_,h⟩ := lower_level hd hs hz cycle nonbd hv hw ne
    rw [Level] at hy
    exact h ⟨0,(step_zero M).trans hy.symm⟩
  | succ k ih =>
    rcases le_or_gt (rankMat M) (cod W) with h|h
    · exact h.trans (Nat.le_add_right _ _)
    obtain ⟨v,hv,w,hw,ne⟩ := find_pair hW h
    obtain ⟨y,hy,hy',hny⟩ := lower_level hd hs hz cycle nonbd hv hw ne
    have ht := ih (adapted_rest hd hs hW hv hw ne) hy hy' hny
    have hc := rest_cod M W v w
    omega

end Quad.Ext.RankStep

namespace Quad.Ext
open RankStep

/-- An alternating two-form with nonzero cohomology represented in
exterior degrees at most k has rank at most twice k. -/
theorem rank_limited {J K : Type} [Fintype J] [LinearOrder J] [Field K] [CharP K 2]
    {k : ℕ} (M : J → J → K) (hd : ∀ i, M i i = 0) (hs : ∀ i j, M i j = M j i)
    (h : bad k M) : rankMat M ≤ 2*k := by
  obtain ⟨z,hz,hc,hn⟩ := h
  have h₁ := rank_level hd hs (adapted_top M) (level_of_small hz ⊤) hc hn
  have h₂ := (⊤ : Submodule K (J → K)).finrank_quotient_add_finrank
  rw [finrank_top] at h₂
  unfold cod at h₁
  omega

end Quad.Ext

#print axioms Quad.Ext.rank_limited

