module
public import Dense50.Seed
public import Dense50.Support

/-! Unconditional results. The number k counts the independent summands.
The period theorem allows arbitrary laws. The set corollary gives linear
subspaces of codimension O(d^(k/(k−1)+ε)) in 2k A for every fixed k ≥ 2. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open scoped Pointwise

theorem all_input : AllInput := by
  intro E _ _ _ _
  exact seed E

/-- One convolution contracts the mean entropy deficiency by C λ^β when
the input is λ-spread in mean projected entropy, for every 0 < β < 1. -/
theorem smoothing {β : ℝ} (b : 0 < β) (u : β < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module (ZMod 2) E],
      ∀ (S : Flat E) (P : LawFam E) (l : ℝ), 0 < l → Fits P S → Spread S P l →
      h S (addLaw P P) ≤ C*l^β*h S P := by
  obtain ⟨C,c,a⟩ := contraction b u
  exact ⟨C,c,fun E _ _ _ _ S P l hl => a l hl E (seed E) S P⟩

/-- Total variation via every Boolean event. conv p (k−1) is the law
of a sum of exactly k independent draws from p. All constants are
uniform in dimension, input distribution and accuracy. -/
theorem total_variation {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module (ZMod 2) E],
    ∀ (p : Point E) (η : ℝ), 0 < η → ∃ T : Flat E,
      (codim T : ℝ) ≤ bits p * (1+C*bits p/η^2)^(1/((k:ℝ)-1)+ε) ∧
      ∀ v ∈ T, ∀ A : E → Bool, |swing (conv p (k-1)) v A| < η := by
  have e : (↑(k-1):ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  obtain ⟨D,d,a⟩ := scale_result all_input (show 1 ≤ k-1 by omega)
    (show 1/(↑(k-1):ℝ) < 1/((k:ℝ)-1)+ε by rw [e]; linarith)
  exact ⟨4*D*log 2,mul_pos (by positivity) pos_two,periods_of_scale a⟩

theorem even_sumsets {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module (ZMod 2) E],
    ∀ (A : Finset E), A.Nonempty → ∃ T : Flat E, (∀ x ∈ T, x ∈ (2*k) • A) ∧
      (codim T : ℝ) ≤ C*(log (1 / (A.dens : ℝ)) / log 2)^(1+1/((k:ℝ)-1)+ε) := by
  obtain ⟨C,c,a⟩ := total_variation hk he
  have t : 0 < (k:ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast (show 1 < k by omega))
  have l := pos_two
  let s := 1/((k:ℝ)-1)+ε
  have ps : 0 < s := by unfold s; positivity
  have m : PeriodBound (k-1) s C := a
  refine ⟨(4*log 2+C)^s,by positivity,?_⟩
  intro E _ _ _ _ A u
  have r := power_form u ps c m
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at r
  rw [add_assoc (1:ℝ) (1/((k:ℝ)-1)) ε]
  exact r

/-- Partial result towards Green 50. The requested linear exponent 1
is still open. -/
theorem ten_sumsets {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module (ZMod 2) E],
    ∀ (A : Finset E), A.Nonempty → ∃ T : Flat E, (∀ x ∈ T, x ∈ (10:ℕ) • A) ∧
      (codim T : ℝ) ≤ C*(log (1 / (A.dens : ℝ)) / log 2)^(5/4+ε) := by
  have a := even_sumsets (k:=5) (by decide) he
  norm_num at a ⊢
  exact a

#print axioms smoothing
#print axioms total_variation
#print axioms even_sumsets
#print axioms ten_sumsets
end Dense50
