module
public import Dense50.UniversalOrderBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uncrossing a distribution on a finite lattice under submodular constraints. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section
open Finset
namespace Dense50
namespace UnivOrder

variable {X I : Type} [Fintype X] [Lattice X]

/-- Equal mass is removed from each of two points and deposited at both
their infimum and their supremum. -/
def slide (p : X → ℝ) (x y : X) (t : ℝ) (z : X) : ℝ :=
  p z - t*(atom x z + atom y z) + t*(atom (x ⊓ y) z + atom (x ⊔ y) z)

lemma sum_slide {p : X → ℝ} (hp : ∑ z, p z = 1) (x y : X) (t : ℝ) :
    ∑ z, slide p x y t z = 1 := by
  simp only [slide,sum_add_distrib,sum_sub_distrib,← mul_sum,hp,sum_atom]
  ring

omit [Fintype X] in
lemma slide_nonneg {p : X → ℝ} (hp : ∀ z, 0 ≤ p z) {x y : X} (hxy : x ≠ y)
    {t : ℝ} (ht : 0 ≤ t) (htx : t ≤ p x) (hty : t ≤ p y) (z : X) :
    0 ≤ slide p x y t z := by
  apply add_nonneg _ (mul_nonneg ht (add_nonneg (atom_nonneg _ _) (atom_nonneg _ _)))
  apply sub_nonneg.mpr
  by_cases hx : x = z
  · subst z
    simpa [atom,hxy.symm] using htx
  by_cases hy : y = z
  · subst z
    simpa [atom,hxy] using hty
  simpa [atom,hx,hy] using hp z

lemma av_slide (p : X → ℝ) (x y : X) (t : ℝ) (f : X → ℝ) :
    av (slide p x y t) f = av p f - t*(f x + f y) +
      t*(f (x ⊓ y) + f (x ⊔ y)) := by
  have aux (a : X) : ∑ z, atom a z * f z = f a := av_atom a f
  simp only [av,slide,add_mul,sub_mul,mul_assoc,sum_sub_distrib,sum_add_distrib,
    ← mul_sum,aux]

omit [Fintype X] in
lemma strict_square_gain (r : X → ℝ) (rs : StrictMono r)
    (rm : ∀ x y, r (x ⊓ y) + r (x ⊔ y) = r x + r y)
    {x y : X} (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) :
    (r x)^2 + (r y)^2 < (r (x ⊓ y))^2 + (r (x ⊔ y))^2 := by
  have hx := sub_pos.mpr (rs (inf_lt_left.mpr hxy))
  have hy := sub_pos.mpr (rs (inf_lt_right.mpr hyx))
  rw [show r (x ⊔ y) = r x + r y - r (x ⊓ y) by linarith only [rm x y]]
  linarith only [mul_pos hx hy]

/-- Maximize the second moment of the modular rank among all feasible
probability vectors. Incomparable support points would allow a strict gain. -/
theorem uncross (r : X → ℝ) (R : ℝ) (f : I → X → ℝ) (c : I → ℝ)
    (rs : StrictMono r) (rm : ∀ x y, r (x ⊓ y) + r (x ⊔ y) = r x + r y)
    (fs : ∀ i x y, f i (x ⊓ y) + f i (x ⊔ y) ≤ f i x + f i y)
    (init : ∃ p ∈ admissible r R, ∀ i, av p (f i) ≤ c i) :
    ∃ p ∈ admissible r R, (∀ i, av p (f i) ≤ c i) ∧
      ∀ x y, 0 < p x → 0 < p y → x ≤ y ∨ y ≤ x := by
  let S := admissible r R ∩ {p | ∀ i, av p (f i) ≤ c i}
  have hS : IsCompact S := by
    refine (compact_admissible r R).inter_right ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_le (cont_av (f i)) continuous_const)
  obtain ⟨q,hq,hc⟩ := init
  let sqrank (x : X) := r x ^ 2
  obtain ⟨p,⟨hp,hf⟩,hmax⟩ := hS.exists_isMaxOn ⟨q,hq,hc⟩
    (cont_av sqrank).continuousOn
  refine ⟨p,hp,hf,fun x y hx hy => ?_⟩
  by_contra! hn
  obtain ⟨hxy,hyx⟩ := hn
  have hne : x ≠ y := fun he => hxy he.le
  let t := min (p x) (p y)
  have ht : 0 < t := lt_min hx hy
  have hmem : slide p x y t ∈ S := by
    refine ⟨⟨slide_nonneg hp.1 hne ht.le (min_le_left _ _) (min_le_right _ _),
      sum_slide hp.2.1 x y t,?_⟩,fun i => ?_⟩
    · rw [av_slide,rm,sub_add_cancel]
      exact hp.2.2
    · rw [av_slide]
      linarith only [hf i,mul_le_mul_of_nonneg_left (fs i x y) ht.le]
  have hle : av (slide p x y t) sqrank ≤ av p sqrank := hmax hmem
  rw [av_slide] at hle
  have hlt : sqrank x + sqrank y < sqrank (x ⊓ y) + sqrank (x ⊔ y) :=
    strict_square_gain r rs rm hxy hyx
  linarith only [hle,mul_lt_mul_of_pos_left hlt ht]

end UnivOrder
end Dense50
