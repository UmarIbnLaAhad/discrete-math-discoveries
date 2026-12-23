module

public import Quad.Space

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public noncomputable section
open Module Finset
open scoped Pointwise
namespace Quad.Iteration

variable {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

/-- A dense affine slice which is filled by three copies of its intersection. -/
def Solved (A : Set V) (b : ℝ) : Prop :=
  ∃ x : V, ∃ H : Submodule F V,
    (cod H : ℝ) ≤ b ∧
    A.ncard * Nat.card ↥H ≤ (A ∩ coset x H).ncard * Nat.card V ∧
    (A ∩ coset x H) + (A ∩ coset x H) + (A ∩ coset x H) = coset x H

lemma Solved.mono {A : Set V} {a b : ℝ} (h : Solved A a) (hab : a ≤ b) :
    Solved A b := by
  obtain ⟨x,H,hx,hc,ht⟩ := h
  exact ⟨x,H,hx.trans hab,hc,ht⟩

def slice (A : Set V) (a : V) (K : Submodule F V) : Set K := {x | a+(x:V) ∈ A}

def shift (a : V) (K : Submodule F V) (x : K) : V := a+(x:V)

lemma shift_injective (a : V) (K : Submodule F V) : Function.Injective (shift a K) := by
  intro x y e
  exact Subtype.ext (add_left_cancel e)

lemma slice_image (A : Set V) (a : V) (K : Submodule F V) :
    shift a K '' slice A a K = A ∩ coset a K := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hx, by simp [coset, shift]⟩
  · rintro ⟨hz,hK⟩
    refine ⟨⟨z-a,hK⟩,?_,?_⟩
    · simpa [slice] using hz
    · simp [shift]

lemma slice_card (A : Set V) (a : V) (K : Submodule F V) :
    (slice A a K).ncard = (A ∩ coset a K).ncard := by
  rw [← slice_image]
  exact (Set.ncard_image_of_injective _ (shift_injective _ _)).symm

lemma coset_eq {a b : V} {K : Submodule F V} (hb : b ∈ coset a K) :
    coset b K = coset a K := by
  change b-a ∈ K at hb
  ext z
  change z-b ∈ K ↔ z-a ∈ K
  exact ⟨fun h => by simpa using K.add_mem h hb, fun h => by simpa using K.sub_mem h hb⟩

section Count

variable [FiniteDimensional F V]

lemma log_card : Real.logb 2 (Nat.card V : ℝ) = finrank F V := by
  rw [Module.natCard_eq_pow_finrank (K := F), show Nat.card F = 2 from Nat.card_zmod _,
    Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

lemma loss_formula {A : Set V} (ha : A.Nonempty) :
    LogLoss A = (finrank F V : ℝ) - Real.logb 2 A.ncard := by
  let : Finite V := Module.finite_of_finite F
  have hc : 0 < (A.ncard : ℝ) := by exact_mod_cast ((Set.ncard_pos (Set.toFinite _)).mpr ha)
  have hv : 0 < (Nat.card V : ℝ) := by exact_mod_cast (Nat.card_pos (α := V))
  rw [LogLoss, Real.logb_div hv.ne' hc.ne', log_card (V := V)]

lemma loss_nonneg {A : Set V} (ha : A.Nonempty) : 0 ≤ LogLoss A := by
  let : Finite V := Module.finite_of_finite F
  have hc : 0 < (A.ncard : ℝ) := by exact_mod_cast ((Set.ncard_pos (Set.toFinite _)).mpr ha)
  refine Real.logb_nonneg (by norm_num) ((one_le_div hc).mpr ?_)
  exact_mod_cast (Set.ncard_le_ncard (Set.subset_univ A)).trans_eq (Set.ncard_univ V)

/-- Double-count the translated sections. Any point of a densest nonempty
coset gives the same coset and can serve as its origin. -/
lemma dense (A : Set V) (ha : A.Nonempty) (H : Submodule F V) :
    ∃ a ∈ A, A.ncard * Nat.card ↥H ≤ (A ∩ coset a H).ncard * Nat.card V := by
  classical
  let : Finite V := Module.finite_of_finite F
  let : Fintype V := Fintype.ofFinite V
  let f (v : V) : ℕ := if v ∈ A then 1 else 0
  have hsum : ∑ v, f v = A.ncard := by
    rw [Set.ncard_eq_toFinset_card', show A.toFinset = univ.filter (fun v => v ∈ A) by ext; simp]
    exact (card_filter _ _).symm
  have hs (a : V) : ∑ x : H, f (a+(x:V)) = (A ∩ coset a H).ncard := by
    rw [← slice_card, Set.ncard_eq_toFinset_card',
      show (slice A a H).toFinset = univ.filter (fun x : H => a+(x:V) ∈ A) by
        ext z
        rw [Set.mem_toFinset, mem_filter]
        exact ⟨fun hz => ⟨mem_univ _,hz⟩, fun hz => hz.2⟩]
    exact (card_filter _ _).symm
  have he : ∑ a, (A ∩ coset a H).ncard = A.ncard * Nat.card ↥H := by
    simp_rw [← hs]
    rw [sum_comm]
    have hm (x : H) : (∑ a, f (a+(x:V))) = A.ncard :=
      (Equiv.sum_comp (Equiv.addRight (x:V)) f).trans hsum
    simp_rw [hm]
    rw [sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]
  obtain ⟨b,_,hb⟩ := univ.exists_max_image (fun a => (A ∩ coset a H).ncard) univ_nonempty
  have hmax : A.ncard * Nat.card ↥H ≤ (A ∩ coset b H).ncard * Nat.card V := by
    rw [← he, Nat.card_eq_fintype_card, mul_comm _ (Fintype.card V),
        ← card_univ, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hb
  have hpos : 0 < (A ∩ coset b H).ncard * Nat.card V :=
    lt_of_lt_of_le (Nat.mul_pos ((Set.ncard_pos (Set.toFinite _)).mpr ha) Nat.card_pos) hmax
  have hp : 0 < (A ∩ coset b H).ncard := Nat.pos_of_mul_pos_right hpos
  obtain ⟨a,ha,hb⟩ := (Set.ncard_pos (Set.toFinite _)).mp hp
  exact ⟨a,ha,by rw [coset_eq hb]; exact hmax⟩

/-- Restricting to K costs cod K, but the retained density pays for all
of this cost except the initial choice of a coset of H. -/
lemma slice_cost {A : Set V} (ha : A.Nonempty) {K H : Submodule F V} {D : Set K}
    (hd : D.Nonempty) (hc : A.ncard * Nat.card ↥H ≤ D.ncard * Nat.card V) :
    (cod K : ℝ) + LogLoss D ≤ (cod H : ℝ) + LogLoss A := by
  let : Finite V := Module.finite_of_finite F
  have h₁ : 0 < (A.ncard : ℝ) := by exact_mod_cast ((Set.ncard_pos (Set.toFinite _)).mpr ha)
  have h₂ : 0 < (D.ncard : ℝ) := by exact_mod_cast ((Set.ncard_pos (Set.toFinite _)).mpr hd)
  have h₃ : 0 < (Nat.card ↥H : ℝ) := by exact_mod_cast (Nat.card_pos (α := ↥H))
  have h₄ : 0 < (Nat.card V : ℝ) := by exact_mod_cast (Nat.card_pos (α := V))
  have hc' : (A.ncard : ℝ) * Nat.card ↥H ≤ (D.ncard : ℝ) * Nat.card V := by exact_mod_cast hc
  have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (mul_pos h₁ h₃) hc'
  rw [Real.logb_mul h₁.ne' h₃.ne', Real.logb_mul h₂.ne' h₄.ne', log_card, log_card] at he
  have hf (L : Submodule F V) : (cod L:ℝ) + finrank F L = finrank F V := by
    exact_mod_cast L.finrank_quotient_add_finrank
  rw [loss_formula ha, loss_formula hd]
  linarith only [he, hf H, hf K]

end Count
end Quad.Iteration

