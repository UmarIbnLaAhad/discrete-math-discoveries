module
public import Quad.Iteration

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Module Finset
open scoped Pointwise
namespace Quad
namespace TwoIter
open Iteration
variable {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  {q : V → Dual F U} {B : Family F U V}

/-- Every pair of shifts by the same vector has unchanged sum. -/
lemma cancel_shift (a x y : V) : (a+x)+(a+y) = x+y := by
  have ht : a+a = 0 := by
    rw [← two_smul F, show (2:F) = 0 by decide, zero_smul]
  rw [add_add_add_comm,ht,zero_add]

/-- A linear subspace in the double sum of a section lifts to one
in the full double sum, with only the cost of restricting the domain. -/
lemma lift_sum {A : Set V} {a : V} {K : Submodule F V} {H : Submodule F K}
    (h : (H : Set K) ⊆ slice A a K + slice A a K) :
    (↑(H.map K.subtype) : Set V) ⊆ A+A := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp (h hz)
  exact Set.mem_add.mpr ⟨a+(x:V),hx,a+(y:V),hy,cancel_shift _ _ _⟩

/-- The equation indexed by u is linear on its own polar radical after
translating by the known zero. -/
private def linear_on_ker (hq : Polar q B) (a : V) (ha : q a = 0) (u : U) :
    LinearMap.ker (B u) →ₗ[F] F where
  toFun x := q (a+(x:V)) u
  map_add' x y := by
    have h := shifted_polar hq a (x:V) (y:V) u
    rw [ha,LinearMap.mem_ker.mp x.property] at h
    simp only [LinearMap.zero_apply,add_zero] at h
    change q (a+((x:V)+(y:V))) u = _
    rw [add_assoc] at h
    exact add_right_cancel (h.trans (twice _).symm)
  map_smul' c x := by
    have hc : ∀ t : F, t = 0 ∨ t = 1 := by decide
    rcases hc c with rfl | rfl
    · simp [ha]
    · simp

variable [FiniteDimensional F V]

/-- Remove one coefficient direction at a cost of at most rank plus one. -/
lemma remove_one (hq : Polar q B) (a : V) (ha : q a = 0) (u : U) :
    ∃ K : Submodule F V, cod K ≤ finrank F (LinearMap.range (B u)) + 1 ∧
      ∀ x ∈ K, ∀ v ∈ Submodule.span F ({u} : Set U), q (a+x) v = 0 := by
  let L := LinearMap.ker (B u)
  let f : L →ₗ[F] F := linear_on_ker hq a ha u
  refine ⟨f.ker.map L.subtype,?_,?_⟩
  · rw [lift_cod]
    have hs : cod L = finrank F (LinearMap.range (B u)) :=
      (B u).quotKerEquivRange.finrank_eq
    have hc : cod f.ker = finrank F f.range := f.quotKerEquivRange.finrank_eq
    rw [hs,hc]
    exact Nat.add_le_add_left (f.range.finrank_le.trans_eq (finrank_self F)) _
  · rintro _ ⟨x,hx,rfl⟩ v hv
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    have he : q (a+(x:V)) u = 0 := LinearMap.mem_ker.mp hx
    change q (a+(x:V)) (c • u) = 0
    rw [map_smul,he,smul_zero]

lemma budget {r s d : ℕ} (he : r = s+1) (hd : d ≤ 4*r + 1) :
    d + (5*s^2 + 2^s) ≤ 5*r^2 + 2^r := by
  subst r
  have h : 2^s ≤ (2:ℕ)^(s+1) := Nat.pow_le_pow_right (by decide) (by omega)
  nlinarith

/-- High rank input, separated from the induction over the equation count. -/
def RegularCase : Prop :=
  ∀ (U V : Type) [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [FiniteDimensional F U] [FiniteDimensional F V]
    (q : V → Dual F U) (B : Family F U V), Polar q B → q 0 = 0 →
    (∀ u : U, u ≠ 0 → 4 * finrank F U < finrank F (LinearMap.range (B u))) →
    ∃ H : Submodule F V, cod H ≤ 2^finrank F U ∧ (H : Set V) ⊆ zeros q + zeros q

def AtRank (n : ℕ) : Prop :=
  ∀ (U V : Type) [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [FiniteDimensional F U] [FiniteDimensional F V]
    (q : V → Dual F U) (B : Family F U V), finrank F U = n → Polar q B →
    (zeros q).Nonempty →
    ∃ H : Submodule F V, cod H ≤ 5*(finrank F U)^2 + 2^finrank F U ∧
      (H : Set V) ⊆ zeros q + zeros q

theorem induction_bound (regular : RegularCase) (n : ℕ) : AtRank n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U V _ _ _ _ _ _ q B hdim hq hne
    obtain ⟨a,ha⟩ := hne
    change q a = 0 at ha
    by_cases hr : ∀ u : U, u ≠ 0 → 4 * finrank F U < finrank F (LinearMap.range (B u))
    · let p := fun x => q (a+x)
      have hp : Polar p B := by
        intro x y u
        simp only [p,add_zero]
        exact shifted_polar hq a x y u
      have hp₀ : p 0 = 0 := by simp [p,ha]
      obtain ⟨H,hH,hfill⟩ := regular U V p B hp hp₀ hr
      refine ⟨H,hH.trans (Nat.le_add_left _ _),?_⟩
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp (hfill hz)
      exact Set.mem_add.mpr ⟨a+x,hx,a+y,hy,cancel_shift a x y⟩
    · push Not at hr
      obtain ⟨u,hu,hle⟩ := hr
      obtain ⟨K,hcost,hs⟩ := remove_one hq a ha u
      let S := Submodule.span F ({u} : Set U)
      obtain ⟨D,hD⟩ := S.exists_isCompl
      have hd : finrank F D = cod S := (S.quotientEquivOfIsCompl D hD).finrank_eq.symm
      have eq : finrank F U = finrank F D + 1 := by
        have h₁ : cod S + finrank F S = finrank F U := S.finrank_quotient_add_finrank
        have h₂ : finrank F S = 1 := finrank_span_singleton hu
        omega
      have hzero : zeros (reduced q a D K) = slice (zeros q) a K := reduced_zeros hD hs
      have hnext : (zeros (reduced q a D K)).Nonempty := by
        rw [hzero]
        refine ⟨0,?_⟩
        change q (a+0) = 0
        rwa [add_zero]
      have il : finrank F D < n := by omega
      obtain ⟨H,hH,hi⟩ := ih _ il D K (reduced q a D K) (restrictFamily B D K)
        rfl (reduced_polar hq a D K) hnext
      rw [hzero] at hi
      refine ⟨H.map K.subtype,?_,lift_sum hi⟩
      rw [lift_cod]
      exact (Nat.add_le_add_left hH _).trans (budget eq (hcost.trans (Nat.add_le_add_right hle 1)))

end TwoIter
end Quad

#print axioms Quad.TwoIter.induction_bound

