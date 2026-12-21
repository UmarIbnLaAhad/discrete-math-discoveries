import GraphTerms.Groups

noncomputable section
open Finset
open scoped Classical
namespace GraphTerms

variable {G : Graph} {V A B C I H : VSet}

def N (G : Graph) (V S : VSet) := V.filter fun v => ∃ u ∈ S, G.Adj u v

lemma memN {v : ℕ} : v ∈ N G V A ↔ v ∈ V ∧ ∃ u ∈ A, G.Adj u v :=
  mem_filter

lemma N_sub (G : Graph) (V A : VSet) : N G V A ⊆ V := filter_subset _ _

lemma N_dis (V : VSet) (h : Ind G A) : Disjoint (N G V A) A := by
  refine disjoint_left.mpr fun v hv ha => ?_
  obtain ⟨_,u,hu,e⟩ := memN.mp hv
  exact h hu ha e

/-- Connectedness of the induced graph on the displayed, nonempty label set. -/
def Conn (G : Graph) (V : VSet) : Prop :=
  V.Nonempty ∧ ∀ A ⊆ V, A.Nonempty → A ≠ V →
     ∃ u ∈ A, ∃ v ∈ V \ A, G.Adj u v

lemma Conn.neighbor (h : Conn G V) (big : 1 < V.card) {v : ℕ} (hv : v ∈ V) :
    ∃ w ∈ V, G.Adj v w := by
  have ne : ({v}:VSet) ≠ V := by intro e; rw [← e,card_singleton] at big; omega
  obtain ⟨a,ha,w,hw,e⟩ := h.2 {v} (singleton_subset_iff.mpr hv) (by simp) ne
  rw [mem_singleton.mp ha] at e
  exact ⟨w,(mem_sdiff.mp hw).1,e⟩

lemma hall (h : ∀ T ⊆ A, T.card ≤ (N G B T).card) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑A ∧ ∀ i ∈ A, f i ∈ B ∧ G.Adj i (f i) := by
  let t : A → VSet := fun i => B.filter fun j => G.Adj i.val j
  have hh : ∀ S : Finset A, S.card ≤ (S.biUnion t).card := by
    intro S
    have sub : S.image Subtype.val ⊆ A := by
      intro v hv
      obtain ⟨u,_,rfl⟩ := mem_image.mp hv
      exact u.property
    have hs : N G B (S.image Subtype.val) ⊆ S.biUnion t := by
      intro v hv
      obtain ⟨vb,w,hw,adj⟩ := memN.mp hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨vb,adj⟩⟩
    have bound := (h _ sub).trans (card_le_card hs)
    rwa [card_image_of_injective _ Subtype.val_injective] at bound
  obtain ⟨g,inj,hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hh
  refine ⟨fun i => if hi : i ∈ A then g ⟨i,hi⟩ else 0, ?_,?_⟩
  · intro i hi j hj eq
    change i ∈ A at hi
    change j ∈ A at hj
    simp only [dite_eq_left hi, dite_eq_left hj] at eq
    exact congrArg Subtype.val (inj eq)
  · intro i hi
    simp only [dite_eq_left hi]
    exact mem_filter.mp (hg ⟨i,hi⟩)

def Strict (G : Graph) (H : VSet) : Prop :=
  ∀ A ⊆ H, Ind G A → A.Nonempty → A.card < (N G H A).card

lemma Strict.bound (s : Strict G H) (pos : H.Nonempty) (A : VSet) (ah : A ⊆ H)
    (ind : Ind G A) : 2*A.card < H.card := by
  by_cases t : A.Nonempty
  · have lt := s A ah ind t
    have le := card_le_card (union_subset (N_sub G H A) ah)
    rw [card_union_of_disjoint (N_dis H ind)] at le
    omega
  · rw [not_nonempty_iff_eq_empty.mp t,card_empty]
    have := card_pos.mpr pos
    omega

lemma Strict.matching (s : Strict G H) (ah : A ⊆ H) (ind : Ind G A) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑A ∧ ∀ i ∈ A, f i ∈ H \ A ∧ G.Adj i (f i) := by
  apply hall
  intro T ta
  by_cases ne : T.Nonempty
  · refine (s T (ta.trans ah) (ind.sub ta) ne).le.trans (card_le_card ?_)
    intro v hv
    obtain ⟨vh,u,hu,a⟩ := memN.mp hv
    exact memN.mpr ⟨mem_sdiff.mpr ⟨vh,fun va => ind (ta hu) va a⟩,u,hu,a⟩
  · simp [not_nonempty_iff_eq_empty.mp ne]

/-- Maximize deficiency and, subject to this, maximize cardinality. -/
def Critical (G : Graph) (V I : VSet) : Prop :=
  I ⊆ V ∧ Ind G I ∧ ∀ A ⊆ V, Ind G A →
    A.card + (N G V I).card ≤ I.card + (N G V A).card ∧
    (I.card < A.card → A.card + (N G V I).card < I.card + (N G V A).card)

lemma get_critical (G : Graph) (V : VSet) : ∃ I, Critical G V I := by
  let S := V.powerset.filter (Ind G)
  let score := fun A : VSet => (A.card:ℤ) - (N G V A).card
  have ne : S.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset V),ind_empty G⟩⟩
  obtain ⟨M,hm,hmax⟩ := S.exists_max_image score ne
  let L := S.filter fun A => score A = score M
  obtain ⟨I,hi,largest⟩ := L.exists_max_image Finset.card ⟨M,mem_filter.mpr ⟨hm,rfl⟩⟩
  obtain ⟨hi,eq⟩ := mem_filter.mp hi
  obtain ⟨iv,ind⟩ := mem_filter.mp hi
  refine ⟨I,mem_powerset.mp iv,ind,?_⟩
  intro A av ai
  have ha : A ∈ S := mem_filter.mpr ⟨mem_powerset.mpr av,ai⟩
  have le := hmax A ha
  have tie : score A = score M → A.card ≤ I.card := fun e => largest A (mem_filter.mpr ⟨ha,e⟩)
  unfold score at le eq tie
  omega

lemma Critical.rest (h : Critical G V I) :
    Strict G (V \ (N G V I ∪ I)) := by
  let H := V \ (N G V I ∪ I)
  intro A ah ind ne
  have d : Disjoint I A := by
    exact disjoint_left.mpr fun v hv ha => (mem_sdiff.mp (ah ha)).2 (mem_union_right _ hv)
  have cross : ∀ i ∈ I, ∀ a ∈ A, ¬G.Adj i a := by
    intro i hi a ha e
    obtain ⟨av,an⟩ := mem_sdiff.mp (ah ha)
    exact an (mem_union_left _ (memN.mpr ⟨av,i,hi,e⟩))
  have ok : Ind G (I ∪ A) := by
    intro u hu v hv adj
    rcases mem_union.mp hu with u₁|u₂ <;> rcases mem_union.mp hv with v₁|v₂
    · exact h.2.1 u₁ v₁ adj
    · exact cross _ u₁ _ v₂ adj
    · exact cross _ v₁ _ u₂ adj.symm
    · exact ind u₂ v₂ adj
  have sub : N G V (I ∪ A) ⊆ N G V I ∪ N G H A := by
    intro x hx
    obtain ⟨xv,u,hu,e⟩ := memN.mp hx
    rcases mem_union.mp hu with hI|hA
    · exact mem_union_left _ (memN.mpr ⟨xv,u,hI,e⟩)
    by_cases z : x ∈ N G V I
    · exact mem_union_left _ z
    have xh : x ∈ H := mem_sdiff.mpr ⟨xv,fun k => (mem_union.mp k).elim z
      (fun xi => cross _ xi _ hA e.symm)⟩
    exact mem_union_right _ (memN.mpr ⟨xh,u,hA,e⟩)
  have t := (h.2.2 _ (union_subset h.1 (ah.trans sdiff_subset)) ok).2
  have e := (card_le_card sub).trans (card_union_le _ _)
  rw [card_union_of_disjoint d] at t
  have := card_pos.mpr ne
  change A.card < (N G H A).card
  omega

lemma Critical.hall (h : Critical G V I) (D : VSet) (dc : D ⊆ N G V I) :
    D.card ≤ (N G I D).card := by
  let J := I \ N G I D
  have ji : J ⊆ I := sdiff_subset
  have sub : N G V J ⊆ N G V I \ D := by
    intro v hv
    obtain ⟨vv,j,hj,e⟩ := memN.mp hv
    exact mem_sdiff.mpr ⟨memN.mpr ⟨vv,j,ji hj,e⟩,fun vd =>
      (mem_sdiff.mp hj).2 (memN.mpr ⟨ji hj,v,vd,e.symm⟩)⟩
  have le := card_le_card sub
  have m := (h.2.2 J (ji.trans h.1) (h.2.1.sub ji)).1
  have eq : J.card + (N G I D).card = I.card := card_sdiff_add_card_eq_card (N_sub _ _ _)
  have := card_sdiff_add_card_eq_card dc
  omega

lemma Critical.groups (h : Critical G V I) (con : Conn G V) (big : 1 < V.card) :
    ∃ p, Groups G (N G V I) I p := by
  obtain ⟨f,inj,hf⟩ := GraphTerms.hall h.hall
  let C := N G V I
  have assign : ∀ i ∈ I, ∃ v ∈ C, G.Adj i v ∧ ∀ u ∈ C, f u = i → u = v := by
    intro i hi
    by_cases ex : ∃ u ∈ C, f u = i
    · obtain ⟨u,hu,rfl⟩ := ex
      exact ⟨u,hu,(hf _ hu).2.symm,fun _ hv e => inj hv hu e⟩
    obtain ⟨v,vv,e⟩ := con.neighbor big (h.1 hi)
    exact ⟨v,memN.mpr ⟨vv,i,hi,e⟩,e,fun u hu e => (ex ⟨u,hu,e⟩).elim⟩
  let p := fun i => if h' : i ∈ I then Classical.choose (assign i h') else 0
  have hp (i : ℕ) (hi : i ∈ I) : p i ∈ C ∧ G.Adj i (p i) ∧ ∀ u ∈ C, f u = i → u = p i := by
    unfold p
    rw [dite_eq_left hi]
    exact Classical.choose_spec (assign i hi)
  exact ⟨p,N_dis V h.2.1,h.2.1,fun i hi => (hp i hi).1,fun i hi => (hp i hi).2.1,
    fun v hv => ⟨f v,(hf v hv).1,((hp _ (hf v hv).1).2.2 v hv rfl).symm⟩⟩

end GraphTerms
