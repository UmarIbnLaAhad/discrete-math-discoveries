module
public import Cubic.Bilinear

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Quad Quad.Iteration Finset Module
open scoped Pointwise

namespace Cubic
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder J]
abbrev ambient (J : Type) := J → F

def restricted (p : I → ambient J → F) (a : ambient J)
    (H : Submodule F (ambient J)) (i : I) (x : H) := p i (a+x)

theorem restricted_system {p : I → ambient J → F} {es : I → List (Edge J)}
    (hp : ∀ i, CubicPart (p i) (es i)) (a : ambient J)
    (H : Submodule F (ambient J)) (hs : ∀ i, Rect (polar (es i)) H H H) :
    ∃ B : Family F (I → F) H, Polar (combined (restricted p a H)) B ∧
      zeros (combined (restricted p a H)) = slice (locus p) a H := by
  apply to_system
  intro i x y z
  have he := (hp i a x y z).trans (hs i x x.2 y y.2 z z.2)
  simpa only [third,diff,restricted,Submodule.coe_add,Submodule.coe_zero,
    add_zero,zero_add,add_assoc] using he

/-- A binary cubic system with an explicit codimension charge given by
the sum of its individual top divided-power indices. -/
theorem density_bound (p : I → ambient J → F) (es : I → List (Edge J))
    (hp : ∀ i, CubicPart (p i) (es i)) (ha : (locus p).Nonempty) :
    Solved (locus p) (18 * (∑ i, (size (es i) : ℝ)) + 29 * LogLoss (locus p)) := by
  obtain ⟨H,hc,hr⟩ := common_space es
  obtain ⟨a,ha',hd⟩ := dense _ ha H
  have hs : (slice (locus p) a H).Nonempty := ⟨0, by simpa [slice] using ha'⟩
  rw [←slice_card] at hd
  obtain ⟨B,hb,he⟩ := restricted_system hp a H hr
  have hs' := hs
  rw [← he] at hs'
  have hq := quadratic_density _ B hb hs'
  rw [he] at hq
  have hc' : (cod H:ℝ) ≤ 18 * ∑ i, (size (es i) : ℝ) := by exact_mod_cast hc
  exact (transfer hd hq).mono (by linarith only [hc',slice_cost ha hs hd])

/-- A second version lets the caller prescribe any solution. -/
theorem given_point (p : I → ambient J → F) (es : I → List (Edge J))
    (hp : ∀ i, CubicPart (p i) (es i)) {a : ambient J} (ha : a ∈ locus p) :
    ∃ W : Submodule F (ambient J), cod W ≤ 18 * (∑ i, size (es i)) + 13*Fintype.card I ∧
    (locus p ∩ coset a W) + (locus p ∩ coset a W) + (locus p ∩ coset a W) = coset a W := by
  obtain ⟨H,hc,hr⟩ := common_space es
  obtain ⟨B,hb,he⟩ := restricted_system hp a H hr
  have h0 : (0:H) ∈ zeros (combined (restricted p a H)) := by
    rw [he]
    simpa [slice] using ha
  obtain ⟨W,hw,ht⟩ := prescribed _ B hb h0
  rw [finrank_pi] at hw
  rw [he] at ht
  refine ⟨W.map H.subtype,?_,?_⟩
  · rw [lift_cod]
    omega
  · have e := congrArg (fun D => shift a H '' D) ht
    rw [←shift_sum,shift_inter,shift_coset] at e
    simpa only [shift,Submodule.coe_zero,add_zero] using e

end Cubic
#print axioms Cubic.density_bound
#print axioms Cubic.given_point
