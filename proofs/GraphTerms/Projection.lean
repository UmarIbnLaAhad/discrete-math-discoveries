import GraphTerms.Boolean

noncomputable section
open Finset
open scoped Classical
namespace GraphTerms

variable {G : Graph} {U W J T : VSet}

def support (G : Graph) (U : VSet) := U.powerset.filter (fun T => alt (val G) T ≠ 0)

def fiber (G : Graph) (W T : VSet) :=
  (W.powerset.filter (fun B => alt (val G) (T ∪ B) ≠ 0)).card

def sectionCoeff (G : Graph) (T A : VSet) :=
  alt (fun X => val G (X ∪ A)) T

lemma split_F (G : Graph) (dis : Disjoint U W) :
    F G (U ∪ W) = ∑ T ∈ U.powerset, fiber G W T := by
  simpa only [F, fiber, sum_boole, Nat.cast_id] using
    powers_union (fun T => if alt (val G) T ≠ 0 then (1:ℕ) else 0) dis

@[simp] lemma F_empty (G : Graph) : F G ∅ = 1 := by simp [F,filter_singleton,val]
@[simp] lemma fiber_empty (G : Graph) (W : VSet) : fiber G W ∅ = F G W := by
  simp [fiber,F]

lemma section_ind (h : sectionCoeff G T J ≠ 0) : Ind G J := by
  by_contra bad
  apply h
  unfold sectionCoeff alt
  refine sum_eq_zero fun A _ => ?_
  have no : ¬Ind G (A ∪ J) := fun h => bad (h.sub subset_union_right)
  simp [val,no]

/-- Every subset of W \ J occurs as the trace of a nonzero term. -/
lemma trace_lower (d : Disjoint T W) (hj : J ⊆ W) (ne : sectionCoeff G T J ≠ 0)
    (big : ∀ A ⊆ W, J ⊂ A → sectionCoeff G T A = 0) :
    2^(W.card-J.card) ≤ fiber G W T := by
  let f := sectionCoeff G T
  let L := W.powerset.filter (fun B => alt (val G) (T ∪ B) ≠ 0)
  suffices sub : (W \ J).powerset ⊆ L.image (fun B => B \ J) by
    rw [← card_sdiff_of_subset hj, ← card_powerset]
    exact (card_le_card sub).trans card_image_le
  intro A hA
  have h := mem_powerset.mp hA
  have hdis : Disjoint A J := disjoint_left.mpr fun _ ha => (mem_sdiff.mp (h ha)).2
  have hsub : A ⊆ W := h.trans sdiff_subset
  have nz : alt (fun X => f (X ∪ J)) A ≠ 0 := by
    rw [alt_delta, empty_union]
    · exact ne
    intro X hx hx'
    obtain ⟨x,xx⟩ := nonempty_iff_ne_empty.mpr hx'
    apply big _ (union_subset (hx.trans hsub) hj)
    exact ⟨subset_union_right, fun e => (mem_sdiff.mp (h (hx xx))).2 (e (mem_union_left _ xx))⟩
  obtain ⟨B,hB,ht⟩ := lift_term hdis nz
  refine mem_image.mpr ⟨A ∪ B,mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset hsub (hB.trans hj)),?_⟩,?_⟩
  · rw [alt_union _ (d.mono_right (union_subset hsub (hB.trans hj)))]
    exact ht
  · ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h' => h'.1.resolve_right (fun hb => h'.2 (hB hb)),
      fun ha => ⟨Or.inl ha,(mem_sdiff.mp (h ha)).2⟩⟩

lemma fiber_lower (d : Disjoint T W) {a : ℕ}
    (ha : ∀ A ⊆ W, Ind G A → A.card ≤ a) (ex : ∃ J ⊆ W, sectionCoeff G T J ≠ 0) :
    2^(W.card-a) ≤ fiber G W T := by
  let B := W.powerset.filter fun A => sectionCoeff G T A ≠ 0
  have hb : B.Nonempty := by
    obtain ⟨J,hj,ne⟩ := ex
    exact ⟨J,mem_filter.mpr ⟨mem_powerset.mpr hj,ne⟩⟩
  obtain ⟨J,hj,hmax⟩ := B.exists_max_image Finset.card hb
  obtain ⟨hj,hne⟩ := mem_filter.mp hj
  have j := mem_powerset.mp hj
  refine le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left
    (ha _ j (section_ind hne)) W.card)) (trace_lower d j hne ?_)
  intro A hA ht
  by_contra h
  exact (not_lt_of_ge (hmax _ (mem_filter.mpr ⟨mem_powerset.mpr hA,h⟩)))
    (card_lt_card ht)

lemma project_from (d : Disjoint U W) {a : ℕ}
    (ha : ∀ A ⊆ W, Ind G A → A.card ≤ a) (L : Finset VSet)
    (good : ∀ T ∈ L, T ⊆ U ∧ ∃ J ⊆ W, sectionCoeff G T J ≠ 0) :
    L.card * 2^(W.card-a) ≤ F G (U ∪ W) := by
  rw [split_F G d, ← Nat.nsmul_eq_mul, ← sum_const]
  apply le_trans (sum_le_sum (s := L)
    (fun T ht => fiber_lower (d.mono_left (good T ht).1) ha (good T ht).2))
  exact sum_le_sum_of_subset (fun T ht => mem_powerset.mpr (good T ht).1)

lemma support_good (G : Graph) (U W : VSet) (T : VSet) (ht : T ∈ support G U) :
    T ⊆ U ∧ ∃ J ⊆ W, sectionCoeff G T J ≠ 0 := by
  obtain ⟨ht,ne⟩ := mem_filter.mp ht
  exact ⟨mem_powerset.mp ht, ∅,empty_subset _,by simpa [sectionCoeff] using ne⟩

theorem projection (d : Disjoint U W) {a : ℕ} (ha : ∀ A ⊆ W, Ind G A → A.card ≤ a) :
    F G U * 2^(W.card-a) ≤ F G (U ∪ W) :=
  project_from d ha (support G U) (support_good G U W)

theorem projection_edge (d : Disjoint U W) {a : ℕ}
    (ha : ∀ A ⊆ W, Ind G A → A.card ≤ a)
    {u v : ℕ} (hu : u ∈ U) (hv : v ∈ W) (adj : G.Adj u v) :
    (F G U + 1) * 2^(W.card-a) ≤ F G (U ∪ W) := by
  have no : ¬ Ind G {u,v} := fun h => h (by simp) (by simp) adj
  have skip : {u} ∉ support G U := by
    have eq : alt (val G) {u} = 0 := by
      rw [show ({u}:VSet) = insert u ∅ from rfl, alt_insert _ (by simp)]
      simp [val]
    simp [support,eq]
  have good : ∀ T ∈ insert {u} (support G U), T ⊆ U ∧ ∃ J ⊆ W, sectionCoeff G T J ≠ 0 := by
    intro T hT
    rcases mem_insert.mp hT with rfl|h
    · refine ⟨singleton_subset_iff.mpr hu, {v},singleton_subset_iff.mpr hv,?_⟩
      rw [sectionCoeff,show ({u}:VSet) = insert u ∅ from rfl,alt_insert _ (by simp)]
      simp only [alt_empty,empty_union,show insert u (∅:VSet) = {u} by rfl]
      simp [val, no]
    · exact support_good G U W T h
  have h := project_from d ha _ good
  rw [card_insert_of_notMem skip] at h
  exact h

theorem cover_lower {a : ℕ} (ha : ∀ A ⊆ W, Ind G A → A.card ≤ a) :
    2^(W.card-a) ≤ F G W := by
  simpa using projection (U := ∅) (by simp) ha

end GraphTerms
