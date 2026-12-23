module

public import Quad.IterationBase

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public noncomputable section
open Module Finset
open scoped Pointwise
namespace Quad.Iteration

variable {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

lemma shift_sum {K : Submodule F V} (a : V) (X : Set K) :
    shift a K '' X + shift a K '' X + shift a K '' X = shift a K '' (X+X+X) := by
  have htwo : a+a = 0 := by
    rw [← two_smul F, show (2:F) = 0 by decide, zero_smul]
  have h3 (x y z : K) : shift a K (x+y+z) =
      shift a K x + shift a K y + shift a K z := by
    simp only [shift, Submodule.coe_add]
    calc
      _ = (a+a) + (a + ((x:V)+(y:V)+(z:V))) := by rw [htwo, zero_add]
      _ = _ := by abel
  ext v
  constructor
  · intro h
    obtain ⟨w,hw,_,⟨z,hz,rfl⟩,rfl⟩ := Set.mem_add.mp h
    obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩ := Set.mem_add.mp hw
    exact ⟨x+y+z, Set.mem_add.mpr ⟨x+y, Set.mem_add.mpr ⟨x,hx,y,hy,rfl⟩, z,hz,rfl⟩, h3 x y z⟩
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨w,hw,z,hz,rfl⟩ := Set.mem_add.mp hs
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp hw
    exact Set.mem_add.mpr ⟨_, Set.mem_add.mpr ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩,
      _,⟨z,hz,rfl⟩,(h3 x y z).symm⟩

lemma shift_coset {K : Submodule F V} (a : V) (b : K) (J : Submodule F K) :
    shift a K '' coset b J = coset (shift a K b) (J.map K.subtype) := by
  ext v
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine Submodule.mem_map.mpr ⟨z-b,hz,?_⟩
    simp [shift]
  · intro hv
    obtain ⟨z,hz,he⟩ := Submodule.mem_map.mp hv
    refine ⟨z+b, ?_, ?_⟩
    · simpa [coset] using hz
    · change (z:V) = v - (a + (b:V)) at he
      simp only [shift, Submodule.coe_add, he]
      abel

lemma shift_inter {K : Submodule F V} (A : Set V) (a : V) (b : K) (J : Submodule F K) :
    shift a K '' (slice A a K ∩ coset b J) = A ∩ coset (shift a K b) (J.map K.subtype) := by
  rw [← shift_coset]
  ext z
  constructor
  · rintro ⟨x,⟨hx,hj⟩,rfl⟩
    exact ⟨hx,x,hj,rfl⟩
  · rintro ⟨hz,x,hx,rfl⟩
    exact ⟨x,⟨hz,hx⟩,rfl⟩

lemma lift_cod [FiniteDimensional F V] {K : Submodule F V} (J : Submodule F K) :
    cod (J.map K.subtype) = cod K + cod J := by
  have hf : finrank F J = finrank F (J.map K.subtype) :=
    (Submodule.equivMapOfInjective K.subtype K.injective_subtype J).finrank_eq
  have h₁ := (J.map K.subtype).finrank_quotient_add_finrank
  have h₂ := K.finrank_quotient_add_finrank
  have h₃ := J.finrank_quotient_add_finrank
  unfold cod
  omega

lemma transfer [FiniteDimensional F V] {K : Submodule F V} {A : Set V} {a : V}
    (hd : A.ncard * Nat.card ↥K ≤ (slice A a K).ncard * Nat.card V)
    {b : ℝ} (h : Solved (slice A a K) b) : Solved A ((cod K : ℝ) + b) := by
  let : Finite V := Module.finite_of_finite F
  obtain ⟨z,J,hj,hc,ht⟩ := h
  refine ⟨shift a K z, J.map K.subtype, ?_, ?_, ?_⟩
  · rw [lift_cod, Nat.cast_add]
    exact add_le_add_right hj _
  · rw [← shift_inter, Set.ncard_image_of_injective _ (shift_injective _ _)]
    have he : Nat.card ↥J = Nat.card ↥(J.map K.subtype) :=
      Nat.card_congr (Submodule.equivMapOfInjective K.subtype K.injective_subtype J).toEquiv
    rw [← he]
    apply Nat.le_of_mul_le_mul_left (c := Nat.card ↥K) _ Nat.card_pos
    calc
      _ = (A.ncard * Nat.card ↥K) * Nat.card ↥J := by ring
      _ ≤ ((slice A a K).ncard * Nat.card V) * Nat.card ↥J := Nat.mul_le_mul_right _ hd
      _ = ((slice A a K).ncard * Nat.card ↥J) * Nat.card V := by ring
      _ ≤ ((slice A a K ∩ coset z J).ncard * Nat.card ↥K) * Nat.card V :=
        Nat.mul_le_mul_right _ hc
      _ = _ := by ring
  · rw [← shift_inter, shift_sum, ht, shift_coset]

lemma solve_fat [FiniteDimensional F V] (A : Set V) (h : fat A) : Solved A 0 := by
  have htop : coset (0:V) (⊤ : Submodule F V) = Set.univ := by
    ext x
    simp [coset]
  refine ⟨0, ⊤, ?_, ?_, ?_⟩
  · rw [cod, Submodule.finrank_quotient]
    simp
  · rw [htop, Set.inter_univ]
    have he := Nat.card_congr (Submodule.topEquiv : (⊤ : Submodule F V) ≃ₗ[F] V).toEquiv
    rw [he]
  · rw [htop, Set.inter_univ]
    exact Set.eq_univ_of_forall h

end Quad.Iteration

