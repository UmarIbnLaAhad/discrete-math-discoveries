module
public import Support50.Moments
/-! Sections of finite downsets. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section

open Finset
namespace Support50

variable {n : ℕ} {i : Fin n} {U S : J n} {D : Family n}

structure Good (U : J n) (D : Family n) : Prop where
  positive : 0 < D.card
  sub : ∀ s ∈ D, s ⊆ U
  closed : Closed D

def low (i : Fin n) (D : Family n) := D.filter (fun s => i ∉ s)
def high (i : Fin n) (D : Family n) := (D.filter (fun s => i ∈ s)).image (fun s => s.erase i)

lemma low_iff : S ∈ low i D ↔ S ∈ D ∧ i ∉ S := by simp [low]

lemma high_iff : S ∈ high i D ↔ insert i S ∈ D ∧ i ∉ S := by
  unfold high
  rw [mem_image]
  constructor
  · rintro ⟨s,h,rfl⟩
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact ⟨by rwa [insert_erase b], notMem_erase _ _⟩
  · rintro ⟨h,k⟩
    exact ⟨_,mem_filter.mpr ⟨h,mem_insert_self _ _⟩,erase_insert k⟩

lemma split_card (i : Fin n) (D : Family n) :
    (high i D).card + (low i D).card = D.card := by
  have inj : Set.InjOn (fun s : J n => s.erase i) ↑(D.filter (fun s => i ∈ s)) := by
    intro x hx y hy e
    have a : i ∈ x := (mem_filter.mp hx).2
    have b : i ∈ y := (mem_filter.mp hy).2
    have c := congrArg (insert i) e
    simpa only [insert_erase a,insert_erase b] using c
  rw [high,card_image_of_injOn inj]
  exact card_filter_add_card_filter_not (fun s => i ∈ s)

lemma high_subset (i : Fin n) (h : Closed D) : high i D ⊆ low i D := by
  intro s hs
  obtain ⟨a,b⟩ := high_iff.mp hs
  exact low_iff.mpr ⟨by simpa [b] using h _ a i,b⟩

lemma Good.ratio (i : Fin n) (h : Good U D) : (high i D).card ≤ (low i D).card :=
  card_le_card (high_subset i h.closed)

lemma Good.low_pos (i : Fin n) (h : Good U D) : 0 < (low i D).card := by
  have a := h.positive
  have b := h.ratio i
  have c := split_card i D
  omega

lemma Good.child_low (_hi : i ∉ U) (h : Good (insert i U) D) : Good U (low i D) := by
  refine ⟨h.low_pos i,?_,?_⟩
  · intro s hs j hj
    obtain ⟨a,b⟩ := low_iff.mp hs
    rcases mem_insert.mp (h.sub _ a hj) with e|e
    · subst j
      contradiction
    · exact e
  · intro s hs j
    obtain ⟨a,b⟩ := low_iff.mp hs
    exact low_iff.mpr ⟨h.closed _ a j,fun m => b (mem_of_mem_erase m)⟩

lemma Good.child_high (hi : i ∉ U) (h : Good (insert i U) D) (p : 0 < (high i D).card) :
    Good U (high i D) := by
  refine ⟨p,fun s hs => (h.child_low hi).sub _ (high_subset i h.closed hs),?_⟩
  intro s hs j
  by_cases e : j=i
  · subst j
    rwa [erase_eq_of_notMem (high_iff.mp hs).2]
  obtain ⟨a,b⟩ := high_iff.mp hs
  refine high_iff.mpr ⟨?_,fun m => b (mem_of_mem_erase m)⟩
  have he : insert i (s.erase j) = (insert i s).erase j := by
    ext k
    simp only [mem_insert,mem_erase]
    grind
  rw [he]
  exact h.closed _ a j

lemma Good.nil (h : Good (∅ : J n) D) : D = {∅} := by
  have sub : D ⊆ {∅} := by
    intro s hs
    exact mem_singleton.mpr (Finset.Subset.antisymm (h.sub s hs) (empty_subset _))
  apply eq_of_subset_of_card_le sub
  rw [card_singleton]
  exact h.positive
