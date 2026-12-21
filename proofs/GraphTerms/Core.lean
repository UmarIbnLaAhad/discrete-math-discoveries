import GraphTerms.Clique

noncomputable section
open Finset
open scoped Classical
namespace GraphTerms

variable {G : Graph} {C A B I J : VSet} {p : ℕ → ℕ}

lemma independent_pair {u v : ℕ} (na : ¬G.Adj u v) : Ind G {u,v} := by
  have na' : ¬G.Adj v u := fun h => na h.symm
  simp [Ind,na,na']

lemma pair_mem {u v : ℕ} (hu : u ∈ C) (hv : v ∈ C)
    (ne : u ≠ v) (na : ¬G.Adj u v) : ({u,v}:VSet) ∈ pairs G C := by
  exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hu (singleton_subset_iff.mpr hv)), by simp [ne], independent_pair na⟩

def universal (G : Graph) (C : VSet) := C \ (pairs G C).biUnion id

lemma universal_cover (G : Graph) (C : VSet) :
    C.card ≤ (universal G C).card + 2*(pairs G C).card := by
  have hs : C ⊆ universal G C ∪ (pairs G C).biUnion id := by
    intro x hx
    by_cases hm : x ∈ (pairs G C).biUnion id
    · exact mem_union_right _ hm
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hm⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ?_
  have e : ∀ T ∈ pairs G C, (id T).card = 2 := fun T h => (mem_filter.mp h).2.1
  rw [sum_congr rfl e,sum_const,smul_eq_mul,mul_comm]

lemma universal_small {i : ℕ} (hi : i ∈ universal G C) (jc : J ⊆ C)
    (ind : Ind G J) (ij : i ∈ J) : J.card = 1 := by
  have sub : J ⊆ {i} := by
    intro v hv
    by_contra h
    have ne : i ≠ v := fun e => h (mem_singleton.mpr e.symm)
    have hm := pair_mem (jc ij) (jc hv) ne (ind ij hv)
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨_,hm,mem_insert_self _ _⟩)
  rw [Subset.antisymm sub (singleton_subset_iff.mpr ij),card_singleton]

lemma noncomplete_bonus (hn : ¬Complete G C) :
    2^C.card + (universal G C).card * 2^(C.card-1) ≤ bonus G C := by
  obtain ⟨J,jc,aj,ij,e⟩ := get_extension (empty_subset C) (ind_empty G)
  have big : 2 ≤ J.card := by
    unfold Complete at hn
    push Not at hn
    obtain ⟨u,hu,v,hv,ne,na⟩ := hn
    have h := ext_ge (empty_subset {u,v}) (show ({u,v}:VSet) ⊆ C from insert_subset hu (singleton_subset_iff.mpr hv))
      (independent_pair na)
    simpa [ne,←e] using h
  have d : Disjoint (interval ∅ J) (Singles (universal G C)) := by
    apply disjoint_left.mpr
    intro A ha h
    obtain ⟨v,hv,rfl⟩ := singles_mem.mp h
    have j := singleton_subset_iff.mp ((interval_mem aj).mp ha).2
    have := universal_small hv jc ij j
    omega
  have sub : interval ∅ J ∪ Singles (universal G C) ⊆ hits C ∅ := by
    apply union_subset
    · intro A ha
      exact mem_filter.mpr ⟨mem_powerset.mpr (((interval_mem aj).mp ha).2.trans jc),
        empty_subset _⟩
    · intro A ha
      obtain ⟨v,hv,rfl⟩ := singles_mem.mp ha
      exact mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (mem_sdiff.mp hv).1),
        empty_subset _⟩
  have u : ∀ i ∈ universal G C, mult G C {i} = 2^(C.card-1) := by
    intro i hi
    obtain ⟨K,kc,ik,hk,he⟩ := get_extension (singleton_subset_iff.mpr (mem_sdiff.mp hi).1)
      (ind_one G i)
    have one := universal_small hi kc hk (singleton_subset_iff.mp ik)
    simp [mult,←he,one]
  have l := sum_le_sum_of_subset (f := mult G C) sub
  rw [sum_union d, sum_singles, sum_congr rfl u,sum_const,smul_eq_mul] at l
  have i := interval_sum aj jc ij e
  simp only [card_empty,pow_zero,mul_one] at i
  rw [i] at l
  simpa only [bonus,mass,card_empty,pow_zero,mul_one] using l

lemma pow_split {k : ℕ} (hk : 0 < k) : 2^k = 2^(k-1)*2 := by
  rw [←pow_succ,Nat.sub_add_cancel hk]

lemma cost_eq {l : ℕ → ℕ} (hc : C.Nonempty) (hl : ∀ i ∈ C, 1 ≤ l i) :
    cost C l + C.card = 2^C.card*(1+∑ i ∈ C, q l i) + 2^(C.card-1)*C.card := by
  have h : ∑ i ∈ C, (2^l i - 1) = C.card + 2*∑ i ∈ C, q l i := by
    simp_rw [sum_congr rfl (fun i hi => q_formula (hl i hi)),sum_add_distrib, sum_const,
      smul_eq_mul,mul_one,←mul_sum]
  unfold cost
  rw [h, Nat.add_right_comm,Nat.sub_add_cancel Nat.lt_two_pow_self.le,pow_split (card_pos.mpr hc)]
  ring

/-- In the all-large case, every non-universal vertex is covered by an
independent pair. Every universal vertex contributes separately to the empty term. -/
theorem Groups.large_lower (g : Groups G C I p) (hc : C.Nonempty)
    (hl : ∀ i ∈ C, 2 ≤ sizes I p i) : cost C (sizes I p) ≤ F G (C ∪ I) := by
  by_cases cl : Complete G C
  · exact g.complete_lower cl
  have h := g.score (Subset.rfl : C ⊆ C) hl
  have b := noncomplete_bonus cl
  have c := Nat.mul_le_mul_left (2^(C.card-1)) (universal_cover G C)
  have co := cost_eq hc (fun i hi => g.pos hi)
  have eq := pow_split (card_pos.mpr hc)
  rw [eq] at h b co
  nlinarith only [h,b,c,co, Nat.zero_le C.card]

end GraphTerms
