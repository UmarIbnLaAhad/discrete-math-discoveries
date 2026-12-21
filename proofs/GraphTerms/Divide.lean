import GraphTerms.Pairs

noncomputable section
open Finset
open scoped Classical
namespace GraphTerms

variable {G : Graph} {U V W C L I : VSet} {p : ℕ → ℕ}

/-- The centers with at least two assigned neighbors. -/
def large (C I : VSet) (p : ℕ → ℕ) := C.filter fun i => 2 ≤ sizes I p i
def orderOfGroups (L : VSet) (l : ℕ → ℕ) := L.card + ∑ i ∈ L, l i
def qs (L : VSet) (l : ℕ → ℕ) := ∑ i ∈ L, q l i

lemma large_sub (C I : VSet) (p : ℕ → ℕ) : large C I p ⊆ C := filter_subset _ _

lemma large_sz {v : ℕ} (h : v ∈ large C I p) : 2 ≤ sizes I p v := (mem_filter.mp h).2

lemma Groups.weak (g : Groups G C I p) {v : ℕ} (h : v ∈ C \ large C I p) : sizes I p v = 1 := by
  obtain ⟨vc,not⟩ := mem_sdiff.mp h
  have := g.pos vc
  have : ¬ 2 ≤ sizes I p v := fun e => not (mem_filter.mpr ⟨vc,e⟩)
  omega

lemma Groups.sum_q (g : Groups G C I p) :
    (∑ i ∈ C, q (sizes I p) i) = qs (large C I p) (sizes I p) := by
  symm
  apply sum_subset (large_sub C I p)
  intro i hi small
  simp [q,g.weak (mem_sdiff.mpr ⟨hi,small⟩)]

lemma Groups.size (g : Groups G C I p) :
    (C ∪ I).card = orderOfGroups (large C I p) (sizes I p) + 2*(C.card - (large C I p).card) := by
  have sub := large_sub C I p
  have h := sum_sdiff sub (f := sizes I p)
  rw [sum_congr (s₁ := C \ large C I p) rfl (fun i hi => g.weak hi),sum_const,
    smul_eq_mul,mul_one,card_sdiff_of_subset sub,g.total] at h
  rw [card_union_of_disjoint g.dis]
  have := card_le_card sub
  unfold orderOfGroups
  omega

lemma Groups.paired (g : Groups G C I p) (wc : W ⊆ C)
    (hw : ∀ v ∈ W, sizes I p v = 1) :
    Paired G (W ∪ I.filter (fun i => p i ∈ W)) := by
  let f := fun v => if h : v ∈ W then Classical.choose (g.onto _ (wc h)) else 0
  have hf (v : ℕ) (hv : v ∈ W) : f v ∈ I ∧ p (f v) = v := by
    unfold f
    rw [dite_eq_left hv]
    exact Classical.choose_spec (g.onto _ (wc hv))
  have inj : Set.InjOn f ↑W := by
    intro u hu v hv e
    exact (hf _ hu).2.symm.trans ((congrArg p e).trans (hf _ hv).2)
  have good : ∀ i ∈ W, f i ∈ I ∧ G.Adj i (f i) := by
    intro i hi
    obtain ⟨a,b⟩ := hf i hi
    have e := g.link _ a
    rw [b] at e
    exact ⟨a,e.symm⟩
  have eq : I.filter (fun i => p i ∈ W) = W.image f := by
    ext i
    constructor
    · intro h
      obtain ⟨hi,hp⟩ := mem_filter.mp h
      have hsingle : (bucket I p (p i)).card ≤ 1 := (hw (p i) hp).le
      have hb : f (p i) ∈ bucket I p (p i) := mem_filter.mpr (hf _ hp)
      exact mem_image.mpr ⟨p i,hp,card_le_one.mp hsingle _ hb _ (mem_filter.mpr ⟨hi,rfl⟩)⟩
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(hf _ hv).1,by rw [(hf _ hv).2];exact hv⟩
  rw [eq]
  exact paired_of_inj (g.dis.mono_left wc) inj good

lemma Groups.all_paired (g : Groups G C I p) (no : large C I p = ∅) :
    Paired G (C ∪ I) := by
  have h := g.paired (Subset.rfl : C ⊆ C)
    (fun i hi => g.weak (by simp [no,hi]))
  rwa [filter_true_of_mem (fun i hi => g.into i hi)] at h

lemma Groups.remove_weak (g : Groups G C I p)
    (con : Conn G (C ∪ I)) (big : 2 < (C ∪ I).card)
    (weak : (C \ large C I p).Nonempty)
    (base : large C I p = ∅ ∨ Conn G (large C I p)) : Removable G (C ∪ I) := by
  let L := large C I p
  let W := C \ L
  let X := I.filter (fun i => p i ∈ L)
  let Y := I.filter (fun i => p i ∈ W)
  have sub := large_sub C I p
  have eq : C ∪ I = (L ∪ X) ∪ (W ∪ Y) := by
    ext i
    have h : i ∈ L → i ∈ C := fun hi => sub hi
    have t : i ∈ I → p i ∈ C := fun hi => g.into _ hi
    simp only [X,Y,W,mem_union,mem_filter,mem_sdiff]
    tauto
  have dis : Disjoint (L ∪ X) (W ∪ Y) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨disjoint_sdiff,g.dis.mono sub (filter_subset _ _)⟩,
      g.dis.symm.mono (filter_subset _ _) sdiff_subset,
      disjoint_left.mpr fun i hx hy =>
        (mem_sdiff.mp (mem_filter.mp hy).2).2 (mem_filter.mp hx).2⟩
  apply Paired.remove (g.paired (W := W) sdiff_subset (fun _ h => g.weak h))
    con big eq dis (weak.mono subset_union_left)
  rcases base with e|h
  · left
    simp [X,L,e]
  · right
    apply h.attach subset_union_left
    intro i hi
    have ix := (mem_union.mp (mem_sdiff.mp hi).1).resolve_left (mem_sdiff.mp hi).2
    exact ⟨p i,(mem_filter.mp ix).2,g.link _ (mem_filter.mp ix).1⟩

lemma separated (ne : L.Nonempty) (disc : ¬Conn G L) :
    2 ≤ L.card ∧ L.card - 1 ≤ (pairs G L).card := by
  have no : ¬∀ A ⊆ L, A.Nonempty → A ≠ L →
      ∃ u ∈ A, ∃ v ∈ L \ A, G.Adj u v := fun h => disc ⟨ne,h⟩
  push Not at no
  obtain ⟨A,al,an,proper,cross⟩ := no
  let B := L \ A
  have d : Disjoint A B := disjoint_sdiff
  have a : 1 ≤ A.card := card_pos.mpr an
  have b : 1 ≤ B.card := by
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨al,proper⟩)
    rw [show B = L \ A by rfl,card_sdiff_of_subset al]
    omega
  have eq : B.card + A.card = L.card := card_sdiff_add_card_eq_card al
  have le : (A ×ˢ B).card ≤ (pairs G L).card := by
    apply card_le_card_of_injOn (fun z => ({z.1,z.2} : VSet))
    · intro z hz
      obtain ⟨u,v⟩ := mem_product.mp hz
      have ne : z.1 ≠ z.2 := fun e => disjoint_left.mp d (e ▸ u) v
      exact pair_mem (al u) (mem_sdiff.mp v).1 ne (cross _ u _ v)
    · rintro ⟨i,j⟩ hij ⟨x,y⟩ hxy e
      obtain ⟨ai,bj⟩ := mem_product.mp hij
      obtain ⟨ax,by'⟩ := mem_product.mp hxy
      change ({i,j}:VSet) = {x,y} at e
      have ixy : i ∈ ({x,y}:VSet) := e ▸ mem_insert_self i {j}
      have jxy : j ∈ ({x,y}:VSet) := e ▸ mem_insert_of_mem (mem_singleton_self j)
      simp only [mem_insert,mem_singleton] at ixy jxy
      exact Prod.ext (ixy.resolve_right (fun h => disjoint_left.mp d (h ▸ ai) by'))
        (jxy.resolve_left (fun h => disjoint_left.mp d ax (h ▸ bj)))
  rw [card_product] at le
  have h : A.card+B.card ≤ A.card*B.card+1 := by
    nlinarith
  omega

lemma Groups.weak_strict (g : Groups G C I p) (con : Conn G (C ∪ I))
    (big : 2 < (C ∪ I).card) (nr : ¬Removable G (C ∪ I)) :
    large C I p ≠ C → Fits (C ∪ I).card (F G (C ∪ I)-1) := by
  let L := large C I p
  have lc : L ⊆ C := large_sub _ _ _
  intro all
  have weak : (C \ L).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff_of_subset lc]
    exact Nat.sub_pos_of_lt (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨lc,all⟩))
  have no : ¬(L = ∅ ∨ Conn G L) := fun h => nr (g.remove_weak con big weak h)
  have ln := nonempty_iff_ne_empty.mpr (show L ≠ ∅ from fun h => no (Or.inl h))
  obtain ⟨two,cnt⟩ := separated ln (show ¬ Conn G L from fun h => no (Or.inr h))
  have pos : ∀ v ∈ L, 1 ≤ sizes I p v := fun _ h => g.pos (lc h)
  have fit : Fits (orderOfGroups L (sizes I p)) (cost L (sizes I p)) :=
    ⟨L,sizes I p,ln,rfl,le_rfl, Or.inr pos⟩
  rw [g.size]
  apply fit.pad
  have h := (Nat.add_le_add_right (basic_bonus G C) _).trans (g.score lc (fun _ h => large_sz h))
  rw [g.sum_q] at h
  have co := cost_eq ln pos
  have le : cost L (sizes I p) + 2 ≤ 2^L.card * (1 + qs L (sizes I p) + (pairs G L).card) := by
    unfold qs
    rw [pow_split (show 0 < L.card by omega)] at co ⊢
    have s : L.card ≤ 2*(pairs G L).card := by omega
    have m := Nat.mul_le_mul_left (2^(L.card-1)) s
    nlinarith only [co,two,m]
  have mul := Nat.mul_le_mul_left (2^(C.card-L.card)) le
  rw [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel (card_le_card lc)] at mul
  rw [Nat.mul_add _ (1 + _),Nat.mul_add _ 1, Nat.mul_one] at mul
  rw [Nat.mul_add] at h
  change 2^(C.card-L.card) * _ ≤ _
  change 2^C.card + (2^C.card * qs L (sizes I p) + 2^C.card * (pairs G L).card) ≤ _ at h
  omega

lemma Groups.no_rest (g : Groups G C I p) (con : Conn G (C ∪ I))
    (big : 2 < (C ∪ I).card) (nr : ¬Removable G (C ∪ I)) :
    Fits (C ∪ I).card (F G (C ∪ I)) := by
  let L := large C I p
  have lc : L ⊆ C := large_sub _ _ _
  by_cases all : L = C
  · have ne : C.Nonempty := by
      by_contra t
      have z := not_nonempty_iff_eq_empty.mp t
      have zi : I = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun i hi => notMem_empty _ (z ▸ g.into _ hi))
      simp [z,zi] at big
    exact ⟨C,sizes I p,ne,by rw [card_union_of_disjoint g.dis,g.total],
      g.large_lower ne (fun _ h => large_sz (all.symm ▸ h)),Or.inr (fun _ h => g.pos h)⟩
  exact (g.weak_strict con big nr all).weaken (Nat.sub_le _ _)

end GraphTerms
