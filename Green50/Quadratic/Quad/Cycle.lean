module
public import Quad.CycleRank
public import Quad.CycleTag

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Finset Module
open scoped Pointwise
namespace Quad.Cycle
variable {r t : ℕ}

theorem doubleGraph_eq (lab : Labels r t) :
    doubleGraph lab = graph lab + graph lab := by
  ext p
  constructor
  · rintro ⟨x,y,rfl⟩
    exact Set.mem_add.mpr ⟨(x,Q lab x),rfl,(y,Q lab y),rfl,rfl⟩
  · intro hp
    obtain ⟨⟨x,u⟩,hx,⟨y,v⟩,hy,rfl⟩ := Set.mem_add.mp hp
    change u = Q lab x at hx
    change v = Q lab y at hy
    subst u v
    exact ⟨x,y,rfl⟩

theorem graph_size (lab : Labels r t) :
    (graph lab).ncard * 2^r = Nat.card (Domain r t × Vec r) := by
  have hr : graph lab = Set.range (fun x => (x,Q lab x)) := by
    ext p
    exact ⟨fun h => ⟨p.1, Prod.ext rfl (Eq.symm h)⟩,by rintro ⟨x,rfl⟩; rfl⟩
  have hi : Function.Injective (fun x => (x,Q lab x)) := by
    intro x y he
    exact congrArg Prod.fst he
  have hv : Nat.card (Vec r) = 2^r := by
    have h : Nat.card F = 2 := by rw [Nat.card_eq_fintype_card]; exact ZMod.card 2
    rw [Vec,Nat.card_fun,h,Nat.card_eq_fintype_card,Fintype.card_fin]
  rw [hr,Set.ncard_range_of_injective hi,Nat.card_prod,hv]

private theorem growth (hr : 6*t+2 ≤ r) :
    2^(t+1) * r.choose t ≤ r.choose (2*t+1) := by
  have step (i : ℕ) (hi : i ≤ 2*t) : 2 * r.choose i ≤ r.choose (i+1) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
    rw [Nat.choose_succ_right_eq, mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hh (j : ℕ) (hj : j ≤ t+1) : 2^j * r.choose t ≤ r.choose (t+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans (step _ (by omega))
  simpa only [show t+(t+1)=2*t+1 by omega] using hh (t+1) le_rfl

theorem exponential_graph (ht : 1 ≤ t) (hr : 6*t+2 ≤ r) (lab : Labels r t)
    (D : Submodule F (Domain r t × Vec r)) (hD : (D : Set _) ⊆ doubleGraph lab) :
    r + 2^(t+1) ≤ finrank F ((Domain r t × Vec r) ⧸ D) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show t ≤ r by omega))
  rw [add_mul]
  exact (Nat.add_le_add_left (growth hr) _).trans (graph_codim ht lab D hD)

/-- On a set containing zero of density at least 2^(-6t-3), the threefold
sumset can require exponential codimension for a linear subspace. -/
theorem exponential_three (t : ℕ) (ht : 1 ≤ t) :
    let r := 6*t+2
    let V := F × Domain r t × Vec r
    let A := tag (defaultLabels r t)
    (0 : V) ∈ A ∧
    1 / (2:ℝ)^(6*t+3) ≤ (A.ncard:ℝ)/Nat.card V ∧
    ∀ L : Submodule F V, (L : Set V) ⊆ A+A+A →
      6*t+2 + 2^(t+1) ≤ finrank F (V ⧸ L) := by
  intro r V A
  exact ⟨zero_mem_tag _,tag_density _,tag_bound _ _ (exponential_graph ht le_rfl _)⟩

end Quad.Cycle
#print axioms Quad.Cycle.graph_size
#print axioms Quad.Cycle.doubleGraph_eq
#print axioms Quad.Cycle.exponential_graph
#print axioms Quad.Cycle.exponential_three
