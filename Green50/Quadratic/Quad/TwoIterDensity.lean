module
public import Quad.TwoIterBase
public import Quad.TwoFirst

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Module Finset
open scoped Pointwise
namespace Quad
namespace TwoIter
open Iteration

private lemma arithmetic {x : ℝ} {r : ℕ} (hx : 0 < x)
    (hℓ : 0 ≤ Real.logb 2 x) (hr : (r:ℝ) ≤ 2 * Real.logb 2 x + 1) :
    5 * Real.logb 2 x + 2 + ((5*r^2+2^r:ℕ):ℝ) ≤ 108*x^2 := by
  let n := ⌈Real.logb 2 x⌉₊
  have hn : Real.logb 2 x ≤ (n:ℝ) := Nat.le_ceil _
  have hu : (n:ℝ) ≤ Real.logb 2 x + 1 := (Nat.ceil_lt_add_one hℓ).le
  have hp : (2:ℝ)^n ≤ 2*x := by
    rw [← Real.rpow_natCast]
    have h := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2 by norm_num) hu
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2),
      Real.rpow_logb (by norm_num) (by norm_num) hx, Real.rpow_one,mul_comm x] at h
    exact h
  have hnr : r ≤ 2*n+1 := by
    exact_mod_cast (show (r:ℝ) ≤ 2*n+1 by linarith only [hr,hn])
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hnr
  rw [pow_succ, mul_comm 2 n,pow_mul] at he
  have hsize : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  have h₁ := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)+1 by positivity) hsize 2
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg r)
    (show (r:ℝ) ≤ 2*(2:ℝ)^n by linarith only [hn,hr,hsize]) 2
  have h₃ := pow_le_pow_left₀ (show 0 ≤ (2:ℝ)^n by positivity) hp 2
  push_cast
  linarith only [he,h₁,h₂,h₃,hn,Nat.cast_nonneg (α:=ℝ) n,sq_nonneg (n:ℝ)]

/-- A dense initial slice pays for all but the isotropic portion of
the domain restriction. The rank induction can then be applied in
the smaller domain to the complementary coefficient space. -/
theorem compose (regular : RegularCase)
    {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [FiniteDimensional F U] [FiniteDimensional F V]
    (q : V → Dual F U) (B : Family F U V) (hq : Polar q B) (ha : (zeros q).Nonempty) :
    ∃ H : Submodule F V, (cod H:ℝ) ≤ 108*((Nat.card V:ℝ)/(zeros q).ncard)^2 ∧
      (H : Set V) ⊆ zeros q + zeros q := by
  obtain ⟨S,H,hH,hS,hv⟩ := two_first q B hq ha
  obtain ⟨a,ha',hd⟩ := dense _ ha H
  obtain ⟨K,hKH,he,hK⟩ := solve_linear hq hv ha'
  obtain ⟨D,hD⟩ := S.exists_isCompl
  have hr : finrank F D = cod S := (S.quotientEquivOfIsCompl D hD).finrank_eq.symm
  have hz : zeros (reduced q a D K) = slice (zeros q) a K := reduced_zeros hD hK
  have hne : (slice (zeros q) a K).Nonempty := by
    refine ⟨0,?_⟩
    change q (a+0) = 0
    rw [add_zero]
    exact ha'
  have hp' := reduced_polar hq a D K
  obtain ⟨J,hJ,hadd⟩ := induction_bound regular (finrank F D) D K
    (reduced q a D K) (restrictFamily B D K) rfl hp' (by rw [hz];exact hne)
  rw [hz] at hadd
  refine ⟨J.map K.subtype,?_,lift_sum hadd⟩
  rw [he,← slice_card] at hd
  have hcost := slice_cost ha hne hd
  have h₀ := loss_nonneg hne
  have h₁ : (cod K:ℝ) ≤ 5 * LogLoss (zeros q) + 2 := by
    linarith only [hH,hcost,h₀]
  have h₂ : (cod J:ℝ) ≤ ((5*(cod S)^2 + 2^(cod S):ℕ):ℝ) :=
    Nat.cast_le.mpr (by rwa [hr] at hJ)
  let _ : Finite V := Module.finite_of_finite F
  have hp : 0 < (Nat.card V:ℝ) / (zeros q).ncard :=
    div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr
      ((Set.ncard_pos (Set.toFinite _)).mpr ha))
  rw [lift_cod,Nat.cast_add]
  exact (add_le_add h₁ h₂).trans (arithmetic hp (loss_nonneg ha) hS)

end TwoIter
end Quad

#print axioms Quad.TwoIter.compose

