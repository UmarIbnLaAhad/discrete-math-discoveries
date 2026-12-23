module

public import Quad.CycleDefs
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Set.Card

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public noncomputable section
open scoped Pointwise
namespace Quad.Cycle

variable {r t : ℕ}

/-- The additional coordinate records whether a graph point or the origin was used. -/
def tag (lab : Labels r t) : Set (F × Domain r t × Vec r) :=
  {0} ∪ ({1} : Set F) ×ˢ graph lab

/-- Three summands, with repetitions allowed. -/
def threeTag (lab : Labels r t) : Set (F × Domain r t × Vec r) :=
  tag lab + tag lab + tag lab

theorem zero_mem_tag (lab : Labels r t) : (0 : F × Domain r t × Vec r) ∈ tag lab :=
  Or.inl rfl

theorem one_mem_tag (lab : Labels r t) (x : Domain r t) :
    ((1 : F),x,Q lab x) ∈ tag lab :=
  Or.inr ⟨rfl,rfl⟩

private theorem tag_Q_zero (lab : Labels r t) : Q lab 0 = 0 := by
  simp [Q]

/-- Explicit equations of degree at most two in the tag and graph coordinates. -/
theorem mem_tag_iff (lab : Labels r t) (b : F) (x : Domain r t) (y : Vec r) :
    (b,x,y) ∈ tag lab ↔
      (∀ J i, (1+b)*x J i = 0) ∧ (∀ j, (1+b)*y j = 0) ∧ y = Q lab x := by
  change ((b,x,y) = ((0:F),(0:Domain r t),(0:Vec r)) ∨ b = 1 ∧ y = Q lab x) ↔ _
  simp only [Prod.mk.injEq]
  constructor
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,h⟩)
    · simp [tag_Q_zero]
    · simp [twice,h]
  · rintro ⟨hx,hy,h⟩
    have bits : ∀ c : F, c = 0 ∨ c = 1 := by decide
    rcases bits b with rfl | rfl
    · left
      refine ⟨rfl, ?_, ?_⟩
      · funext J i
        simpa using hx J i
      · funext j
        simpa using hy j
    · exact Or.inr ⟨rfl,h⟩

theorem tag_equations (lab : Labels r t) :
    tag lab = {p | (∀ J i, (1+p.1)*p.2.1 J i = 0) ∧
      (∀ j, (1+p.1)*p.2.2 j = 0) ∧ p.2.2 = Q lab p.2.1} := by
  ext p
  exact mem_tag_iff lab p.1 p.2.1 p.2.2

private theorem tag_range (lab : Labels r t) :
    tag lab = insert 0 (Set.range (fun x : Domain r t => ((1:F),x,Q lab x))) := by
  ext p
  constructor
  · rintro (h | h)
    · exact Or.inl (Set.mem_singleton_iff.mp h)
    · have he : p.1 = 1 := h.1
      have hy : p.2.2 = Q lab p.2.1 := h.2
      exact Or.inr ⟨p.2.1,Prod.ext he.symm (Prod.ext rfl hy.symm)⟩
  · rintro (rfl | ⟨x,rfl⟩)
    · exact zero_mem_tag lab
    · exact one_mem_tag lab x

private theorem card_F_tag : Nat.card F = 2 := by
  rw [Nat.card_eq_fintype_card]
  exact ZMod.card 2

private theorem card_domain_tag (r t : ℕ) :
    Nat.card (Domain r t) = 2 ^ Module.finrank F (Domain r t) := by
  rw [Module.natCard_eq_pow_finrank (K := F),card_F_tag]

theorem tag_card (lab : Labels r t) :
    (tag lab).ncard = 2 ^ Module.finrank F (Domain r t) + 1 := by
  have h0 : (0 : F × Domain r t × Vec r) ∉
      Set.range (fun x : Domain r t => ((1:F),x,Q lab x)) := by
    rintro ⟨x,h⟩
    exact one_ne_zero (show (1:F) = 0 from congrArg Prod.fst h)
  have hi : Function.Injective (fun x : Domain r t => ((1:F),x,Q lab x)) := by
    intro x y h
    exact congrArg (fun z : F × Domain r t × Vec r => z.2.1) h
  rw [tag_range,Set.ncard_insert_of_notMem h0,Set.ncard_range_of_injective hi,
    card_domain_tag]

theorem tag_card_ge (lab : Labels r t) :
    2 ^ Module.finrank F (Domain r t) ≤ (tag lab).ncard := by
  rw [tag_card]
  exact Nat.le_succ _

theorem tag_density_nat (lab : Labels r t) :
    Nat.card (F × Domain r t × Vec r) ≤ (tag lab).ncard * 2^(r+1) := by
  have hv : Nat.card (Vec r) = 2^r := by
    rw [Vec,Nat.card_fun,card_F_tag,Nat.card_eq_fintype_card,Fintype.card_fin]
  rw [Nat.card_prod,Nat.card_prod,card_F_tag,card_domain_tag,hv]
  calc
    _ = (2 ^ Module.finrank F (Domain r t)) * 2^(r+1) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (tag_card_ge lab)

theorem tag_density (lab : Labels r t) :
    1 / (2 : ℝ)^(r+1) ≤ ((tag lab).ncard : ℝ) / Nat.card (F × Domain r t × Vec r) := by
  have hp : 0 < (Nat.card (F × Domain r t × Vec r) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [div_le_div_iff₀ (by positivity) hp,one_mul]
  exact_mod_cast tag_density_nat lab

private theorem tag_pair {lab : Labels r t} {a b : F × Domain r t × Vec r}
    (ha : a ∈ tag lab) (hb : b ∈ tag lab) : a.2 + b.2 ∈ doubleGraph lab := by
  have point (p : F × Domain r t × Vec r) (hp : p ∈ tag lab) :
      p.2.2 = Q lab p.2.1 :=
    ((mem_tag_iff lab p.1 p.2.1 p.2.2).mp hp).2.2
  refine ⟨a.2.1,b.2.1,Prod.ext rfl ?_⟩
  exact congrArg₂ (· + ·) (point a ha) (point b hb)

private theorem tag_bit {lab : Labels r t} {a : F × Domain r t × Vec r}
    (ha : a ∈ tag lab) (hne : a ≠ 0) : a.1 = 1 := by
  rcases ha with h | h
  · exact (hne (Set.mem_singleton_iff.mp h)).elim
  · exact h.1

/-- In the zero slice, three nonzero tags are impossible. The other two
summands have graph projections, even when one of them is the origin. -/
theorem threeTag_zero (lab : Labels r t) (p : Domain r t × Vec r) :
    ((0:F),p) ∈ threeTag lab ↔ p ∈ doubleGraph lab := by
  constructor
  · intro h
    obtain ⟨z,hz,c,hc,he⟩ := Set.mem_add.mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hz
    have hp : a.2 + b.2 + c.2 = p := congrArg Prod.snd he
    rw [← hp]
    by_cases h₁ : a = 0
    · rw [h₁, Prod.snd_zero, zero_add]
      exact tag_pair hb hc
    by_cases h₂ : b = 0
    · rw [h₂, Prod.snd_zero, add_zero]
      exact tag_pair ha hc
    by_cases h₃ : c = 0
    · rw [h₃, Prod.snd_zero, add_zero]
      exact tag_pair ha hb
    have hbit : a.1 + b.1 + c.1 = 0 := congrArg Prod.fst he
    rw [tag_bit ha h₁,tag_bit hb h₂,tag_bit hc h₃,twice,zero_add] at hbit
    exact (one_ne_zero hbit).elim
  · rintro ⟨x,y,rfl⟩
    refine Set.mem_add.mpr ⟨_,Set.mem_add.mpr
      ⟨_,one_mem_tag lab x,_,one_mem_tag lab y,rfl⟩,_,zero_mem_tag lab,?_⟩
    rw [add_zero,Prod.mk_add_mk,Prod.mk_add_mk,twice]

theorem threeTag_inter_zero (lab : Labels r t) :
    threeTag lab ∩ {z | z.1 = 0} =
      ({0} : Set F) ×ˢ doubleGraph lab := by
  ext z
  rcases z with ⟨b,p⟩
  change ((b,p) ∈ threeTag lab ∧ b = 0) ↔ b = 0 ∧ p ∈ doubleGraph lab
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨rfl,(threeTag_zero lab p).mp h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨(threeTag_zero lab p).mpr h,rfl⟩

/-- Restrict the quotient map to the zero slice. Its kernel is a subspace
of the double graph, and its image cannot have larger rank than the quotient. -/
theorem tag_bound (lab : Labels r t) (k : ℕ)
    (hb : ∀ D : Submodule F (Domain r t × Vec r), (D : Set _) ⊆ doubleGraph lab →
      k ≤ Module.finrank F ((Domain r t × Vec r) ⧸ D))
    (L : Submodule F (F × Domain r t × Vec r)) (hL : (L : Set _) ⊆ threeTag lab) :
    k ≤ Module.finrank F ((F × Domain r t × Vec r) ⧸ L) := by
  let f := L.mkQ.comp (LinearMap.inr F F (Domain r t × Vec r))
  have hsub : (f.ker : Set _) ⊆ doubleGraph lab := by
    intro p hp
    have hz : L.mkQ ((0:F),p) = 0 := LinearMap.mem_ker.mp hp
    have hm : ((0:F),p) ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hz
    exact (threeTag_zero lab p).mp (hL hm)
  exact (hb f.ker hsub).trans (f.quotKerEquivRange.finrank_eq.le.trans f.range.finrank_le)

end Quad.Cycle

#print axioms Quad.Cycle.tag_equations
#print axioms Quad.Cycle.tag_card
#print axioms Quad.Cycle.tag_density
#print axioms Quad.Cycle.threeTag_inter_zero
#print axioms Quad.Cycle.tag_bound
