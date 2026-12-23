module

public import Quad.Criterion
public import Quad.Blocks
public import Quad.Descent
public import Quad.Pencil
public import Quad.Iteration
public import Quad.Slice

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

open Module
open scoped Pointwise
namespace Quad

theorem triple_alt {I J : Type} (B : T3 I J) (ha : AltArray B) : AltArray (tripleArray B) := by
  constructor
  · rintro (i|i|i) (j|j) <;> simp [tripleArray,ha.1]
  · rintro (i|i|i) (j|j) (k|k) <;> simp only [tripleArray] <;> exact ha.2 _ _ _

/-- Geometric extraction and binary descent produce a common isotropic
space for a positive-dimensional family of parameter directions. -/
theorem quadratic_pencil : PencilStatement := by
  apply pencil_of_coord
  intro I J _ _ B ha hz
  let e := Fintype.equivFin (J ⊕ J)
  let : LinearOrder (J ⊕ J) := LinearOrder.lift' e e.injective
  obtain ⟨K,hK,hf,haC,h2,h⟩ :=
    Ext.exterior_criterion (tripleArray B) (triple_alt B ha) hz
  exact descend B ha (split_blocks B h)

variable {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [FiniteDimensional F U] [FiniteDimensional F V]

/-- Polynomial Bogolyubov for the full solution set of an arbitrary
system of quadratic equations over the binary field. -/
theorem quadratic_density (q : V → Dual F U) (B : Family F U V)
    (hq : Polar q B) (ha : (zeros q).Nonempty) : DensityResult (zeros q) :=
  density_reduction quadratic_pencil first_slice q B hq ha

theorem three_affine (q : V → Dual F U) (B : Family F U V)
    (hq : Polar q B) (ha : (zeros q).Nonempty) :
    ∃ x : V, ∃ H : Submodule F V,
      (cod H:ℝ) ≤ 29 * LogLoss (zeros q) ∧
      coset x H ⊆ zeros q + zeros q + zeros q := by
  obtain ⟨x,H,hc,_,he⟩ := quadratic_density q B hq ha
  refine ⟨x,H,hc,?_⟩
  conv_lhs => rw [← he]
  exact Set.add_subset_add (Set.add_subset_add Set.inter_subset_left Set.inter_subset_left)
    Set.inter_subset_left

theorem four_linear (q : V → Dual F U) (B : Family F U V)
    (hq : Polar q B) (ha : (zeros q).Nonempty) :
    ∃ H : Submodule F V, (cod H:ℝ) ≤ 29 * LogLoss (zeros q) ∧
      (H : Set V) ⊆ zeros q + zeros q + zeros q + zeros q := by
  obtain ⟨x,H,hc,_,he⟩ := quadratic_density q B hq ha
  let P := coset x H
  let A := zeros q ∩ P
  have hh : A + A + A = P := he
  have hy : x ∈ A + A + A := by
    rw [hh]
    change x-x ∈ H
    simp
  obtain ⟨_,_,v,hv,_⟩ := Set.mem_add.mp hy
  have ht : P ⊆ zeros q + zeros q + zeros q := by
    rw [← hh]
    exact Set.add_subset_add (Set.add_subset_add Set.inter_subset_left Set.inter_subset_left)
      Set.inter_subset_left
  refine ⟨H,hc,?_⟩
  intro u hu
  have hp : u+v ∈ P := by
    change u+v-x ∈ H
    rw [add_sub_assoc]
    exact H.add_mem hu hv.2
  have h2 : v+v = 0 := by
    rw [← two_smul F v,show (2:F) = 0 by decide,zero_smul]
  exact Set.mem_add.mpr ⟨u+v,ht hp,v,hv.1,by rw [add_assoc,h2,add_zero]⟩

end Quad

#print axioms Quad.quadratic_pencil
#print axioms Quad.quadratic_density
#print axioms Quad.three_affine
#print axioms Quad.four_linear
