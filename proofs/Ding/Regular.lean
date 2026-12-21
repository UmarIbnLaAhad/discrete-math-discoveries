import Ding.Transfer
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace Ding

abbrev SeqQ := ℕ → ℚ

/-- Rational span of all subsequences in the k-kernel (Ding, §2). -/
def kernelSpan (k : ℕ) (f : SeqQ) : Submodule ℚ SeqQ :=
  Submodule.span ℚ {g | ∃ e r : ℕ, r < k^e ∧ g = fun n => f (k^e*n+r)}

def Regular (k : ℕ) (f : SeqQ) : Prop :=
  FiniteDimensional ℚ (kernelSpan k f)

theorem mem_kernel (k : ℕ) (f : SeqQ) (e r : ℕ) (hr : r < k^e) :
    (fun n => f (k^e*n+r)) ∈ kernelSpan k f :=
  Submodule.subset_span (show _ ∈ {g | ∃ e r : ℕ, r < k^e ∧ g = fun n => f (k^e*n+r)}
    from ⟨e,r,hr,rfl⟩)

theorem regular_of_le (k : ℕ) (f : SeqQ) (V : Submodule ℚ SeqQ) [FiniteDimensional ℚ V]
    (h : ∀ e r : ℕ, r < k^e → (fun n => f (k^e*n+r)) ∈ V) : Regular k f := by
  apply Submodule.finiteDimensional_of_le (S₂ := V)
  apply Submodule.span_le.mpr
  rintro _ ⟨e,r,hr,rfl⟩
  exact h e r hr

noncomputable def readProfile {α : Type} (u : ℕ → α) :
    (Set.range u → ℚ) →ₗ[ℚ] SeqQ where
  toFun g n := g ⟨u n,n,rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem of_same_profile {α : Type} (u : ℕ → α) (f : SeqQ)
    (h : ∀ n m, u n = u m → f n = f m) : f ∈ LinearMap.range (readProfile u) := by
  refine ⟨fun a => f (Classical.choose a.property), ?_⟩
  funext n
  exact h _ n (Classical.choose_spec (show u n ∈ Set.range u from ⟨n,rfl⟩))

theorem Scale.regular_four (p : Scale) : Regular 4 (fun n => (p.top n : ℚ)) := by
  let F : SeqQ := fun n => (p.top n : ℚ)
  let X : SeqQ := fun n => (p.baseX n : ℚ)
  let Y : SeqQ := fun n => (p.baseY n : ℚ)
  let V := Submodule.span ℚ ({F,X,Y} : Set SeqQ)
  have : FiniteDimensional ℚ V :=
    FiniteDimensional.span_of_finite ℚ (by simp)
  let : Fintype (Set.range p.profile) := p.finite_profiles.fintype
  let W := LinearMap.range (readProfile p.profile)
  apply regular_of_le 4 F (V ⊔ W)
  intro e r hr
  cases e with
  | zero =>
    simp only [pow_zero] at hr
    have hF : F ∈ V := Submodule.subset_span (by simp)
    simp only [show r = 0 by omega, pow_zero, one_mul, Nat.add_zero]
    exact Submodule.mem_sup_left hF
  | succ e =>
    obtain ⟨a,b,h⟩ := p.transfer e r hr
    have hx : X ∈ V := Submodule.subset_span (by simp)
    have hy : Y ∈ V := Submodule.subset_span (by simp)
    let g : SeqQ := fun n => (p.top (4^(e+1)*n+r) - a*p.baseX n - b*p.baseY n : ℤ)
    have hg : g ∈ W := of_same_profile _ _ (fun n m H => by unfold g; rw [h n m H])
    refine Submodule.mem_sup.mpr ⟨_, V.add_mem (V.smul_mem (a:ℚ) hx) (V.smul_mem (b:ℚ) hy),
      g,hg,?_⟩
    funext n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, F, X, Y, g]
    push_cast
    ring

def extract (V : Submodule ℚ SeqQ) (t : ℕ) : V →ₗ[ℚ] SeqQ where
  toFun f n := f.val (2*n+t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Odd depths require only the even and odd subsequences of the four-kernel. -/
theorem four_to_two {f : SeqQ} (h : Regular 4 f) : Regular 2 f := by
  let V := kernelSpan 4 f
  have : FiniteDimensional ℚ V := h
  let A := LinearMap.range (extract V 0)
  let B := LinearMap.range (extract V 1)
  apply regular_of_le 2 f (V ⊔ (A ⊔ B))
  intro e r hr
  obtain ⟨a,ea⟩ : ∃ a : ℕ, e = 2*a ∨ e = 2*a+1 := ⟨e/2,by omega⟩
  rcases ea with rfl|rfl
  · rw [pow_mul, show (2:ℕ)^2 = 4 by decide] at hr ⊢
    exact Submodule.mem_sup_left (mem_kernel 4 f a r hr)
  rw [pow_succ, pow_mul, show (2:ℕ)^2 = 4 by decide] at hr ⊢
  apply Submodule.mem_sup_right
  by_cases small : r < 4^a
  · apply Submodule.mem_sup_left
    refine ⟨⟨_,mem_kernel 4 f a r small⟩,?_⟩
    funext n
    change f (4^a*(2*n+0)+r) = f (4^a*2*n+r)
    rw [Nat.add_zero, Nat.mul_assoc]
  · apply Submodule.mem_sup_right
    have ht : r-4^a < 4^a := by omega
    refine ⟨⟨_,mem_kernel 4 f a (r-4^a) ht⟩,?_⟩
    funext n
    change f (4^a*(2*n+1)+(r-4^a)) = f (4^a*2*n+r)
    rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.mul_assoc,
      Nat.add_sub_of_le (Nat.le_of_not_gt small)]

end Ding
