module

public import Quad.IterationLift

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public noncomputable section
open Module Finset
open scoped Pointwise
namespace Quad.Iteration

variable {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

variable {q : V → Dual F U} {B : Family F U V}

/-- The polar form is unchanged by a translation of the input. -/
lemma shifted_polar (hq : Polar q B) (a x y : V) (u : U) :
    q (a + (x+y)) u + q (a+x) u + q (a+y) u + q a u = B u x y := by
  have hx := hq (a+x) y u
  have hy := hq a y u
  rw [map_add, LinearMap.add_apply] at hx
  rw [← add_assoc a x y]
  calc
    _ = (q (a+x+y) u + q (a+x) u + q y u + q 0 u) -
          (q (a+y) u + q a u + q y u + q 0 u) +
          (q (a+y) u + q (a+y) u) + (q a u + q a u) := by abel
    _ = _ := by rw [hx, hy, twice, twice]; abel

/-- All equations indexed by S are linear on the translated direction H
since the new origin is a zero. Solving them keeps the entire old section. -/
lemma solve_linear (hq : Polar q B) {S : Submodule F U} {H : Submodule F V}
    (hv : Vanish B S H) {a : V} (ha : a ∈ zeros q) :
    ∃ K : Submodule F V, K ≤ H ∧
      zeros q ∩ coset a H = zeros q ∩ coset a K ∧
      ∀ x ∈ K, ∀ u ∈ S, q (a+x) u = 0 := by
  change q a = 0 at ha
  have h0 : ∀ u ∈ S, q (a+0) u = 0 := by simp [ha]
  let K : Submodule F V :=
    { carrier := {x | x ∈ H ∧ ∀ u ∈ S, q (a+x) u = 0}
      zero_mem' := ⟨H.zero_mem, h0⟩
      add_mem' := by
        rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
        refine ⟨H.add_mem hx hy, fun u hu => ?_⟩
        have h := shifted_polar hq a x y u
        rw [hv u hu x hx y hy, hx' u hu, hy' u hu, ha] at h
        simpa using h
      smul_mem' := by
        rintro c x ⟨hx,hx'⟩
        refine ⟨H.smul_mem c hx, ?_⟩
        have hc : ∀ t : F, t = 0 ∨ t = 1 := by decide
        rcases hc c with rfl | rfl
        · rw [zero_smul]; exact h0
        · rw [one_smul]; exact hx' }
  refine ⟨K, fun _ hx => hx.1, ?_, fun _ hx => hx.2⟩
  ext v
  constructor
  · rintro ⟨hz,hw⟩
    change q v = 0 at hz
    exact ⟨hz, hw, by simp [hz]⟩
  · rintro ⟨hz,hw⟩
    exact ⟨hz,hw.1⟩

/-- Keep only the equations in a complement of S. -/
def reduced (q : V → Dual F U) (a : V) (D : Submodule F U) (K : Submodule F V) :
    K → Dual F D := fun x => (q (a+(x:V))).comp D.subtype

def restrictFamily (B : Family F U V) (D : Submodule F U) (K : Submodule F V) :
    Family F D K where
  toFun := fun u => (B (u:U)).compl₁₂ K.subtype K.subtype
  map_add' := by
    intro u v
    ext x y
    change B ((u:U)+(v:U)) (x:V) (y:V) = B (u:U) (x:V) (y:V) + B (v:U) (x:V) (y:V)
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply]
  map_smul' := by
    intro c u
    ext x y
    change B (c • (u:U)) (x:V) (y:V) = c • B (u:U) (x:V) (y:V)
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply]

lemma reduced_polar (hq : Polar q B) (a : V) (D : Submodule F U) (K : Submodule F V) :
    Polar (reduced q a D K) (restrictFamily B D K) := by
  intro x y u
  change q (a+((x:V)+(y:V))) (u:U) + q (a+(x:V)) (u:U) + q (a+(y:V)) (u:U) +
    q (a+0) (u:U) = B (u:U) (x:V) (y:V)
  rw [add_zero]
  exact shifted_polar hq a _ _ _

lemma reduced_zeros {a : V} {S D : Submodule F U} {K : Submodule F V}
    (hD : IsCompl S D) (hK : ∀ x ∈ K, ∀ u ∈ S, q (a+x) u = 0) :
    zeros (reduced q a D K) = slice (zeros q) a K := by
  ext x
  change (q (a+(x:V))).comp D.subtype = 0 ↔ q (a+(x:V)) = 0
  constructor
  · intro h
    ext u
    obtain ⟨s,hs,d,hd,rfl⟩ := Submodule.mem_sup.mp
      (show u ∈ S ⊔ D by rw [hD.sup_eq_top]; exact Submodule.mem_top)
    have h0 : q (a+(x:V)) d = 0 := DFunLike.congr_fun h ⟨d,hd⟩
    rw [map_add, hK x x.property s hs, h0, zero_add]
    rfl
  · intro h
    rw [h]
    rfl

/-- At most b parameters remain. The two terms in the running budget pay
separately for the isotropic restrictions and the linear equations. -/
def Uniform (b : ℕ) : Prop :=
  ∀ (U V : Type) [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [FiniteDimensional F U] [FiniteDimensional F V]
    (q : V → Dual F U) (B : Family F U V),
    finrank F U ≤ b → Polar q B → (zeros q).Nonempty →
    Solved (zeros q) (12 * (finrank F U : ℝ) + LogLoss (zeros q))

lemma step [FiniteDimensional F U] [FiniteDimensional F V]
    (hq : Polar q B) (ha : (zeros q).Nonempty)
    {S : Submodule F U} {H : Submodule F V} (hv : Vanish B S H)
    (ih : Uniform (cod S)) :
    Solved (zeros q) ((cod H : ℝ) + 12 * (cod S : ℝ) + LogLoss (zeros q)) := by
  obtain ⟨a,ha',hd⟩ := dense _ ha H
  obtain ⟨K,hKH,he,hK⟩ := solve_linear hq hv ha'
  obtain ⟨D,hD⟩ := S.exists_isCompl
  have hr : finrank F D = cod S := (S.quotientEquivOfIsCompl D hD).finrank_eq.symm
  have hz : zeros (reduced q a D K) = slice (zeros q) a K := reduced_zeros hD hK
  have hne : (slice (zeros q) a K).Nonempty := by
    refine ⟨0, ?_⟩
    change q (a+0) = 0
    rw [add_zero]
    exact ha'
  have hnext := ih D K (reduced q a D K) (restrictFamily B D K) hr.le
    (reduced_polar hq a D K) (by rw [hz]; exact hne)
  rw [hz,hr] at hnext
  rw [he, ← slice_card] at hd
  have hcost := slice_cost ha hne hd
  have hk : Nat.card ↥K ≤ Nat.card ↥H := by
    let : Finite V := Module.finite_of_finite F
    exact Nat.card_le_card_of_injective (Submodule.inclusion hKH) (Submodule.inclusion_injective hKH)
  have hd' := (Nat.mul_le_mul_left (zeros q).ncard hk).trans hd
  exact (transfer hd' hnext).mono (by linarith only [hcost])

lemma iterate (hp : PencilStatement) (b : ℕ) : Uniform b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro U V _ _ _ _ _ _ q B hr hq ha
    by_cases hfat : fat (zeros q)
    · exact (solve_fat _ hfat).mono
        (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (loss_nonneg ha))
    obtain ⟨S,H,hcost,hv⟩ := hp U V q B hq hfat
    have hrank : cod S + finrank F S = finrank F U := S.finrank_quotient_add_finrank
    have hlt : cod S < b := by omega
    have hbudget : cod H + 12 * cod S ≤ 12 * finrank F U := by omega
    have hreal : (cod H : ℝ) + 12 * (cod S : ℝ) ≤ 12 * (finrank F U : ℝ) := by
      exact_mod_cast hbudget
    exact (step hq ha hv (ih _ hlt)).mono (by linarith only [hreal])

end Quad.Iteration

namespace Quad

/-- Starting with the weighted isotropic slice, iterate the pencil bound
only on the remaining equations. All linear restrictions together cost
at most the initial logarithmic density loss. -/
theorem density_reduction (hp : PencilStatement) (hf : FirstSlice)
    {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [FiniteDimensional F U] [FiniteDimensional F V]
    (q : V → Module.Dual F U) (B : Family F U V) (hq : Polar q B)
    (ha : (zeros q).Nonempty) : DensityResult (zeros q) := by
  obtain ⟨S,H,hcost,hv⟩ := hf U V q B hq ha
  have h := Iteration.step hq ha hv (Iteration.iterate hp (cod S))
  exact h.mono (b := 29 * LogLoss (zeros q)) (by linarith only [hcost])

end Quad

#print axioms Quad.density_reduction

