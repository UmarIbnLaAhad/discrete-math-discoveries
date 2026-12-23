module
public import Dense50.ExactPeriods
public import Dense50.Results
/-! Absolute constants, quantified before the number of summands,
the space, the input law or set and the accuracy. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open scoped Pointwise

/-- Exact endpoint of the projected-entropy contraction estimate. -/
theorem sharp_smoothing :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module (ZMod 2) E],
    ∀ (S : Flat E) (P : LawFam E) (l : ℝ), 0 < l → Fits P S → Spread S P l →
      h S (addLaw P P) ≤ C*l*h S P := by
  obtain ⟨C,hC,b⟩ := exact_contraction
  exact ⟨C,hC,fun E _ _ _ _ S P l hl => b l hl E (seed E) S P⟩

/-- The total variation bound at simultaneous endpoint exponents. -/
theorem sharp_periods :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module (ZMod 2) E],
    ∀ (k : ℕ), 2 ≤ k → ∀ (a : Point E) (η : ℝ), 0 < η → ∃ T : Flat E,
      (codim T : ℝ) ≤ C*bits a*(1+4*log 2*bits a/η^2)^(1/((k:ℝ)-1)) ∧
      ∀ v ∈ T, ∀ A : E → Bool, |swing (conv a (k-1)) v A| < η := by
  obtain ⟨C,hC,r⟩ := exact_periods all_input
  refine ⟨C,hC,?_⟩
  intro E _ _ _ _ k hk a η hη
  obtain ⟨T,c,g⟩ := r E (k-1) (by omega) a η hη
  refine ⟨T,?_,g⟩
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,←mul_assoc,mul_comm (bits a) C] at c
  rwa [one_div]

/-- The exponent is exactly 1 + 1/(k-1) with no auxiliary factor.
The constant is uniform in k. -/
theorem sharp_sumsets :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module (ZMod 2) E],
    ∀ (k : ℕ), 2 ≤ k → ∀ (A : Finset E), A.Nonempty → ∃ T : Flat E,
      (∀ x ∈ T, x ∈ (2*k) • A) ∧
      (codim T : ℝ) ≤ C*(log (1 / (A.dens : ℝ)) / log 2)^(1+1/((k:ℝ)-1)) := by
  obtain ⟨C,hC,r⟩ := sharp_periods
  refine ⟨8*C,by linarith,?_⟩
  intro E _ _ _ _ k hk A ha
  rw [←bits_on ha]
  let a := unifOn ha
  let s := 1/((k:ℝ)-1)
  have pc : 0 < C := zero_lt_one.trans_le hC
  have lb : (1:ℝ) ≤ (k:ℝ)-1 := by
    have t : (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    linarith
  have ps : 0 < s := div_pos zero_lt_one (zero_lt_one.trans_le lb)
  have us : s ≤ 1 := (div_le_one (zero_lt_one.trans_le lb)).mpr lb
  have n := bits_nonneg a
  have l := pos_two
  have f (T : Flat E) (h : ∀ v ∈ T, ∀ F : E → Bool, |swing (conv a (k-1)) v F| < 1) :
      ∀ x ∈ T, x ∈ (2*k) • A := by
    intro x hx
    have g := period_mem ha (k-1) x (h x hx)
    rwa [Nat.sub_add_cancel (show 1 ≤ k by omega)] at g
  by_cases sm : 4*(bits a*log 2) < 1
  · refine ⟨⊤,f ⊤ (fun v _ => tiny sm (k-1) v),?_⟩
    have z := tax_top (⊤ : Flat E)
    rw [tax,sub_self] at z
    rw [(mul_eq_zero.mp z.symm).resolve_right l.ne']
    change 0 ≤ 8*C*(bits a)^(1+s)
    positivity
  · obtain ⟨T,c,g⟩ := r E k hk a 1 (by norm_num)
    refine ⟨T,f _ g,c.trans ?_⟩
    rw [one_pow,div_one]
    have upper : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have b : 1+4*log 2*bits a ≤ 8*bits a := by
      linarith only [sm,mul_le_mul_of_nonneg_right upper n]
    have x := rpow_le_rpow (by positivity) b ps.le
    rw [mul_rpow (by norm_num) n] at x
    have j : (8:ℝ)^s ≤ 8 := (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤8)
      us).trans_eq (rpow_one _)
    have y := x.trans (mul_le_mul_of_nonneg_right j (by positivity))
    refine (mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ C*bits a)).trans ?_
    have nz : bits a ≠ 0 := by intro e; rw [e] at sm; norm_num at sm
    change C*bits a * (8*(bits a)^s) ≤ 8*C*(bits a)^(1+s)
    rw [add_comm (1:ℝ) s,rpow_add_one nz]
    exact le_of_eq (by ring)

/-- Specialization to ten summands. Green's linear target remains open. -/
theorem ten_endpoint :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module (ZMod 2) E],
    ∀ (A : Finset E), A.Nonempty → ∃ T : Flat E,
      (∀ x ∈ T, x ∈ (10:ℕ) • A) ∧
      (codim T : ℝ) ≤ C*(log (1 / (A.dens : ℝ)) / log 2)^(5/4:ℝ) := by
  obtain ⟨C,c,b⟩ := sharp_sumsets
  refine ⟨C,c,?_⟩
  intro E _ _ _ _ A u
  have z := b E 5 (by decide) A u
  norm_num at z ⊢
  exact z

#print axioms sharp_smoothing
#print axioms sharp_periods
#print axioms sharp_sumsets
#print axioms ten_endpoint
end Dense50
