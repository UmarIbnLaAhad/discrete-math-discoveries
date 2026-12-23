module
public import Dense50.CurvWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Consequences of the two-trial estimate and the mixed estimate.
The input sequence b need only be specified for positive batch sizes. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section
namespace Dense50

/-- The arithmetic part of (D) and (E) at ε = 1/N².
Here r is half the batch size, h the deficiency and l the spread parameter
before the common restriction. -/
def CurvatureEstimate (b : ℕ → ℝ) (r N : ℕ) (l h C : ℝ) : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ e : ℝ,
    b (2*r) - 2*b r ≤ 2*(b (a+2*r)-2*b (a+r)+b a)+e ∧
    e ≤ 1/(N:ℝ)^2*(b (a+2*r)-b a-b (2*r)) + 3*C*(2*r:ℕ)*l*a*h

variable {b : ℕ → ℝ} {r N : ℕ} {l h C : ℝ}

theorem curvature_bound (hr : 1 ≤ r) (hN : 2 ≤ N)
    (hl : 0 ≤ l) (hh : 0 ≤ h) (hC : 0 ≤ C)
    (h₀ : ∀ a : ℕ, 1 ≤ a → 0 ≤ b a)
    (hm : ∀ a c : ℕ, 1 ≤ a → a ≤ c → b a ≤ b c)
    (hc : CurvatureEstimate b r N l h C) :
    b (2*r) - 2*b r ≤ 5*b (N*(2*r))/(N:ℝ)^2 +
        (3*C*N)*((2*r:ℕ):ℝ)^2*l*h := by
  let u : ℕ → ℝ := fun i => b (i*r)
  let err := (3*C*N)*((2*r:ℕ):ℝ)^2*l*h
  have e2 : u 2 = b (2*r) := rfl
  have e1 : u 1 = b r := by simp [u]
  have en : u (2*N) = b (N*(2*r)) := by
    unfold u
    rw [mul_comm 2 N, mul_assoc]
  have h₁ : u 1 ≤ u 2 := by rw [e1,e2]; exact hm _ _ hr (by omega)
  have h₂ : 0 ≤ u 2 := h₀ (2*r) (by omega)
  have hB : 0 ≤ u (2*N) := h₀ (2*N*r) (by
    have p : 0 < N := by omega
    have v : 0 < r := by omega
    exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hs : b (2*r) - 2*b r ≤
      4*u (2*N)/(N:ℝ)^2 + (1/(N:ℝ)^2 * u (2*N) + err) := by
    apply weighted_curvature u N hN h₂ h₁ hB
    intro i hi
    let a := (i+1)*r
    have pa : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
        (by omega) (by omega))
    have ha : a+2*r ≤ 2*N*r := by
      unfold a
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨e,hd,he⟩ := hc a pa
    have bend_i : bend u i = b (a+2*r) - 2*b (a+r) + b a := by
      unfold bend u a
      rw [show (i+3)*r = (i+1)*r+2*r by ring, show (i+2)*r = (i+1)*r+r by ring]
    have ha' : (a:ℝ) ≤ N*((2*r:ℕ):ℝ) := by
      exact_mod_cast show a ≤ N*(2*r) by rw [← mul_assoc, mul_comm N 2]; omega
    rw [bend_i]
    refine hd.trans (add_le_add le_rfl (he.trans (add_le_add ?_ ?_)))
    · exact mul_le_mul_of_nonneg_left (by
        have x : b (a+2*r) ≤ u (2*N) := hm _ _ (by omega) ha
        linarith only [x,h₀ a pa,h₂,e2]) (by positivity)
    · exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ 3*C*(2*r:ℕ)*l))
        hh).trans_eq (by unfold err; ring)
  rw [en] at hs
  exact hs.trans_eq (by unfold err; ring)

/-- Divide by m h and insert the bounds on the two neighbouring ratios. -/
theorem curvature_ratio (hr : 1 ≤ r) (hN : 2 ≤ N)
    (hl : 0 ≤ l) (hh : 0 < h) (hC : 0 ≤ C)
    (h₀ : ∀ a : ℕ, 1 ≤ a → 0 ≤ b a)
    (hm : ∀ a c : ℕ, 1 ≤ a → a ≤ c → b a ≤ b c)
    (hc : CurvatureEstimate b r N l h C)
    {u v : ℝ} (lo : b r / (r*h) ≤ u)
    (hi : b (N*(2*r)) / (((N*(2*r):ℕ):ℝ)*h) ≤ v) :
    b (2*r) / (((2*r:ℕ):ℝ)*h) ≤
      u + (5/(N:ℝ))*v + (3*C*N)*((2*r:ℕ):ℝ)*l := by
  have pr : 0 < r := hr
  have pn : 0 < N := by omega
  have he := curvature_bound hr hN hl hh.le hC h₀ hm hc
  rw [div_le_iff₀ (by positivity)] at lo hi ⊢
  have lu := mul_le_mul_of_nonneg_left lo (by norm_num : (0:ℝ) ≤ 2)
  have hv := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 5)) (by positivity : (0:ℝ) ≤ N^2)
  have z := add_le_add hv (le_refl ((3*C*N)*((2*r:ℕ):ℝ)^2*l*h))
  refine (sub_le_iff_le_add.mp (he.trans z)).trans ?_
  refine (add_le_add le_rfl lu).trans_eq ?_
  push_cast
  field_simp
  ring

end Dense50
