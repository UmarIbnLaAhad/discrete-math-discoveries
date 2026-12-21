import GraphTerms.Projection

noncomputable section
open Finset
open scoped Classical
namespace GraphTerms

/-- An independent set I is assigned to adjacent vertices in C, with no empty group. -/
def bucket (I : VSet) (p : ℕ → ℕ) (v : ℕ) := I.filter (fun i => p i = v)
def sizes (I : VSet) (p : ℕ → ℕ) (v : ℕ) := (bucket I p v).card

structure Groups (G : Graph) (C I : VSet) (p : ℕ → ℕ) : Prop where
  dis : Disjoint C I
  ind : Ind G I
  into : ∀ i ∈ I, p i ∈ C
  link : ∀ i ∈ I, G.Adj i (p i)
  onto : ∀ v ∈ C, ∃ i ∈ I, p i = v

variable {G : Graph} {C I : VSet} {p : ℕ → ℕ}

lemma Groups.pos (g : Groups G C I p) {v : ℕ} (hv : v ∈ C) : 1 ≤ sizes I p v := by
  obtain ⟨i,hi,h⟩ := g.onto v hv
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩⟩

lemma Groups.total (g : Groups G C I p) : ∑ v ∈ C, sizes I p v = I.card :=
  (card_eq_sum_card_fiberwise (f := p) (s := I) (t := C) g.into).symm

lemma sum_images (C I : VSet) (p : ℕ → ℕ) (into : ∀ i ∈ I, p i ∈ C) (g : VSet → ℕ) :
    ∑ R ∈ I.powerset, g (R.image p) =
    ∑ D ∈ C.powerset, (∏ v ∈ D, (2^sizes I p v - 1)) * g D := by
  induction C using Finset.induction_on generalizing I g with
  | empty =>
    have : I = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => notMem_empty _ (into i hi))
    simp [this]
  | @insert v C hv ih =>
    let A := bucket I p v
    let B := I \ A
    have iB : ∀ i ∈ B, p i ∈ C := by
      intro i hi
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      exact (mem_insert.mp (into i hi)).resolve_left (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
    have sB (u : ℕ) (hu : u ∈ C) : sizes B p u = sizes I p u := by
      have ne : u ≠ v := fun h => hv (h ▸ hu)
      unfold sizes
      congr 1
      ext i
      simp only [bucket,B,A,mem_filter,mem_sdiff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun z => ne (h.2.symm.trans z.2)⟩,h.2⟩⟩
    have hprod (D : VSet) (hD : D ∈ C.powerset) :
        ∏ i ∈ D, (2^sizes B p i - 1) = ∏ i ∈ D, (2^sizes I p i - 1) :=
      prod_congr rfl fun i hi => by rw [sB _ (mem_powerset.mp hD hi)]
    have dis : Disjoint B A := disjoint_sdiff.symm
    have split : B ∪ A = I := sdiff_union_of_subset (filter_subset _ _)
    have part (R : VSet) :
        ∑ T ∈ A.powerset, g ((R ∪ T).image p) =
        g (R.image p) + (2^sizes I p v-1) * g (insert v (R.image p)) := by
      have he : (∅:VSet) ∈ A.powerset := mem_powerset.mpr (empty_subset _)
      rw [← add_sum_erase _ _ he, union_empty]
      congr 1
      have hterm : ∀ T ∈ A.powerset.erase ∅,
          g ((R ∪ T).image p) = g (insert v (R.image p)) := by
        intro T ht
        obtain ⟨ne,hT⟩ := mem_erase.mp ht
        obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
        have im : T.image p = {v} := by
          ext x
          simp only [mem_image,mem_singleton]
          constructor
          · rintro ⟨j,hj,rfl⟩
            exact (mem_filter.mp (mem_powerset.mp hT hj)).2
          · rintro rfl
            exact ⟨i,hi,(mem_filter.mp (mem_powerset.mp hT hi)).2⟩
        rw [image_union,im,union_comm,singleton_union]
      rw [sum_congr rfl hterm,sum_const,card_erase_of_mem he,card_powerset,smul_eq_mul]
      rfl
    conv_lhs => rw [← split, powers_union _ dis]
    simp_rw [part]
    rw [sum_add_distrib, ← mul_sum, ih B iB g, ih B iB (fun D => g (insert v D)),
        sum_powerset_insert hv, mul_sum]
    congr 1
    · exact sum_congr rfl fun D hD => by rw [hprod D hD]
    · refine sum_congr rfl fun D hD => ?_
      rw [prod_insert (notMem_mono (mem_powerset.mp hD) hv),hprod D hD,mul_assoc]

/-- A largest independent superset inside the core. -/
def extSize (G : Graph) (C D : VSet) :=
  (C.powerset.filter fun J => D ⊆ J ∧ Ind G J).sup Finset.card

lemma get_extension {D : VSet} (hd : D ⊆ C) (ind : Ind G D) :
    ∃ J ⊆ C, D ⊆ J ∧ Ind G J ∧ J.card = extSize G C D := by
  let S := C.powerset.filter fun J => D ⊆ J ∧ Ind G J
  have ne : S.Nonempty := ⟨D,mem_filter.mpr ⟨mem_powerset.mpr hd,Subset.rfl,ind⟩⟩
  obtain ⟨J,hJ,eq⟩ := exists_mem_eq_sup S ne Finset.card
  obtain ⟨h,a,b⟩ := mem_filter.mp hJ
  exact ⟨J,mem_powerset.mp h,a,b,eq.symm⟩

lemma ext_ge {D J : VSet} (dj : D ⊆ J) (jc : J ⊆ C) (ind : Ind G J) :
    J.card ≤ extSize G C D :=
  le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr jc,dj,ind⟩)

lemma ext_antitone {D E : VSet} (de : D ⊆ E) : extSize G C E ≤ extSize G C D := by
  refine Finset.sup_le fun J hj => ?_
  obtain ⟨h,a,b⟩ := mem_filter.mp hj
  exact ext_ge (de.trans a) (mem_powerset.mp h) b

lemma touches {J : VSet} (ind : Ind G J) {v : ℕ} (hv : v ∉ J) (bad : ¬Ind G (insert v J)) :
    ∃ u ∈ J, G.Adj v u := by
  by_contra! no
  apply bad
  intro a ha b hb
  rcases mem_insert.mp ha with rfl|haJ <;> rcases mem_insert.mp hb with rfl|hbJ
  · exact G.loopless.irrefl _
  · exact no _ hbJ
  · exact fun h => no _ haJ h.symm
  · exact ind haJ hbJ

lemma Groups.dom {D J : VSet} (g : Groups G C I p) (dj : D ⊆ J) (jc : J ⊆ C)
    (ind : Ind G J) (eq : J.card = extSize G C D) {R : VSet} (ri : R ⊆ I)
    (im : R.image p = D) :
    ∀ v ∈ R ∪ (C \ J), ∃ u ∈ J, G.Adj v u := by
  intro v hv
  rcases mem_union.mp hv with hr|hc
  · exact ⟨p v,dj (im ▸ mem_image_of_mem p hr),g.link v (ri hr)⟩
  · obtain ⟨vc,vj⟩ := mem_sdiff.mp hc
    apply touches ind vj
    intro ext
    have := ext_ge (dj.trans (subset_insert v J)) (insert_subset vc jc) ext
    rw [card_insert_of_notMem vj,←eq] at this
    omega

lemma Groups.fiber_ind (g : Groups G C I p) {R : VSet} (ri : R ⊆ I)
    (ind : Ind G (R.image p)) :
    2^(C.card-extSize G C (R.image p)) ≤ fiber G C R := by
  have inc : R.image p ⊆ C := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact g.into i (ri hi)
  obtain ⟨J,jc,dj,ij,eq⟩ := get_extension inc ind
  have dom := g.dom dj jc ij eq ri rfl
  have van : ∀ X ⊆ R ∪ (C \ J), X ≠ ∅ → val G (X ∪ J) = 0 := by
    intro X hx ne
    obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr ne
    obtain ⟨u,hu,a⟩ := dom v (hx hv)
    have bad : ¬Ind G (X ∪ J) := fun t => t (mem_union_left _ hv) (mem_union_right _ hu) a
    simp [val,bad]
  rw [←eq]
  apply trace_lower (g.dis.symm.mono_left ri) jc
  · unfold sectionCoeff
    rw [alt_delta (fun _ hx => van _ (hx.trans subset_union_left))]
    simp [val,ij]
  · intro A ha lt
    have bad : ¬ Ind G A := by
      intro ia
      exact (card_lt_card lt).not_ge (eq ▸ ext_ge (dj.trans lt.1) ha ia)
    by_contra ne
    exact bad (section_ind ne)

end GraphTerms
