import GraphTerms.Equality
import GraphTerms

/-! Closed form and characterization of all minimizers from order 9 on. -/
namespace GraphTerms
open Finset
open scoped Classical

/-- A clique on floor(sqrt n) vertices, with each other vertex
a leaf and group sizes differing by at most one. -/
def Balanced (G : Graph) (V : VSet) : Prop :=
  ∃ (C I : VSet) (p : ℕ → ℕ), V = C ∪ I ∧ Groups G C I p ∧ Complete G C ∧
    (∀ i ∈ I, ∀ v ∈ C, G.Adj i v ↔ p i = v) ∧
    C.card = V.card.sqrt ∧ EvenLoad C (sizes I p) (V.card/C.card)

variable {G : Graph} {V C I : VSet} {p : ℕ → ℕ}

theorem formula_lower (h : Conn G V) : closedForm V.card ≤ (terms G V:ℤ) := by
  have b := (lower h).opt
  have := terms_add_one G V
  rw [closedForm_eq]
  omega

theorem formula_attained (n : ℕ) (hn : 1 ≤ n) :
    ∃ b ∈ outcomes n, (b:ℤ) = closedForm n := by
  obtain ⟨C,l,ne,ck,ord,e⟩ := attain_price (Nat.sqrt_pos.mpr hn) (Nat.sqrt_le_self n)
  obtain ⟨G,V,con,size,costeq⟩ := realize ne l
  refine ⟨terms G V,⟨G,V,size.trans ord,con,rfl⟩,?_⟩
  have := terms_add_one G V
  rw [closedForm_eq,optimum]
  omega

lemma F_pos (G : Graph) (V : VSet) : 0 < F G V := by
  have := terms_add_one G V
  omega

lemma strict_of_fit (h : Fits V.card (F G V-1)) : optimum V.card < F G V := by
  have := F_pos G V
  have t := h.opt
  omega

lemma Groups.forced (g : Groups G C I p) (con : Conn G (C ∪ I))
    (big : 9 ≤ (C ∪ I).card) (nr : ¬Removable G (C ∪ I))
    (eq : (F G (C ∪ I):ℤ) = optimum (C ∪ I).card) : Balanced G (C ∪ I) := by
  have large_all : large C I p = C := by
    by_contra bad
    exact (strict_of_fit (g.weak_strict con (by omega) nr bad)).ne eq.symm
  have pos : C.Nonempty := by
    by_contra no
    have z := not_nonempty_iff_eq_empty.mp no
    have zi : I = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun i hi => notMem_empty _ (z ▸ g.into _ hi))
    simp [z,zi] at big
  have two : ∀ i ∈ C, 2 ≤ sizes I p i := fun _ hi => large_sz (large_all.symm ▸ hi)
  have ord : C.card + ∑ i ∈ C, sizes I p i = (C ∪ I).card := by
    rw [g.total,card_union_of_disjoint g.dis]
  have ck := card_pos.mpr pos
  have bound := price_le pos ord
  have ub := g.large_lower pos two
  have lb := optimum_le ck (show C.card ≤ (C ∪ I).card by omega)
  have co : cost C (sizes I p) = F G (C ∪ I) := by omega
  have cl : Complete G C := by
    by_contra nc
    exact (g.strict_noncomplete pos two nc).ne co
  have csize := unique_k (show 4 ≤ (C ∪ I).card by omega) ck (by omega) (by omega)
  refine ⟨C,I,p,rfl,g,cl,?_,csize,(price_eq_iff pos ord).mp (by omega)⟩
  intro i hi v hv
  constructor
  · intro adj
    by_contra ne
    exact (g.strict_extra cl hi hv adj ne).ne co
  · intro e
    rw [← e];exact g.link i hi

lemma forced_form (con : Conn G V) (big : 9 ≤ V.card)
    (eq : (F G V:ℤ) = optimum V.card) : Balanced G V := by
  have nr : ¬Removable G V := fun rem => (rem.strict con big).ne eq.symm
  obtain ⟨I,ci⟩ := get_critical G V
  obtain ⟨p,g⟩ := ci.groups con (by omega)
  let C := N G V I
  let H := V \ (C ∪ I)
  have parts : (C ∪ I) ∪ H = V := union_sdiff_of_subset (union_subset (N_sub G V I) ci.1)
  by_cases non : H.Nonempty
  · have t := g.with_rest disjoint_sdiff ci.rest non (by rw [parts];exact con)
      (by rw [parts];omega) (by rw [parts];exact nr)
    change Fits ((C ∪ I) ∪ H).card (F G ((C ∪ I) ∪ H)-1) at t
    rw [parts] at t
    exact ((strict_of_fit t).ne eq.symm).elim
  have all : C ∪ I = V := by simpa only [not_nonempty_iff_eq_empty.mp non,union_empty] using parts
  rw [←all] at con big nr eq ⊢
  exact g.forced con big nr eq

theorem equality_iff (con : Conn G V) (big : 9 ≤ V.card) :
    (terms G V:ℤ) = closedForm V.card ↔ Balanced G V := by
  rw [closedForm_eq]
  have b := terms_add_one G V
  constructor
  · exact fun e => forced_form con big (by omega)
  rintro ⟨C,I,p,rfl,g,cl,link,ck,h⟩
  have ne : C.Nonempty := card_pos.mp (by rw [ck]; exact Nat.sqrt_pos.mpr (by omega))
  have ord : C.card + ∑ i ∈ C, sizes I p i = (C ∪ I).card := by
    rw [g.total,card_union_of_disjoint g.dis]
  have e := (price_eq_iff ne ord).mpr h
  rw [clique_leaves g.dis cl g.ind g.into link] at b
  unfold optimum
  rw [←ck]
  omega

#print axioms formula_lower
#print axioms formula_attained
#print axioms equality_iff
end GraphTerms
