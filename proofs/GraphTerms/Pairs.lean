import GraphTerms.Critical
import GraphTerms.Costs

noncomputable section
open Finset
open scoped Classical
namespace GraphTerms

variable {G : Graph} {A B U V W : VSet}

/-- A connected set cannot be cut by an adjacency-closed subset. -/
lemma Conn.closed (h : Conn G V) (av : A ⊆ V) (ne : A.Nonempty)
    (cl : ∀ u ∈ A, ∀ v ∈ V, G.Adj u v → v ∈ A) : A = V := by
  by_contra diff
  obtain ⟨u,hu,v,hv,e⟩ := h.2 A av ne diff
  exact (mem_sdiff.mp hv).2 (cl _ hu _ (mem_sdiff.mp hv).1 e)

lemma conn_of_closed (ne : V.Nonempty)
    (h : ∀ A ⊆ V, A.Nonempty → (∀ u ∈ A, ∀ v ∈ V, G.Adj u v → v ∈ A) → A = V) :
    Conn G V := by
  refine ⟨ne,?_⟩
  intro A av p d
  by_contra! no
  exact d (h _ av p fun u hu v hv e => by
    by_contra nv
    exact no _ hu _ (mem_sdiff.mpr ⟨hv,nv⟩) e)

lemma Conn.inside (h : Conn G A) (av : A ⊆ V)
    (cl : ∀ u ∈ U, ∀ v ∈ V, G.Adj u v → v ∈ U)
    {a : ℕ} (ha : a ∈ A) (hu : a ∈ U) : A ⊆ U := by
  have eq : A ∩ U = A := h.closed inter_subset_left ⟨a,mem_inter.mpr ⟨ha,hu⟩⟩
    (fun _ hx _ hy e => mem_inter.mpr ⟨hy,cl _ (mem_inter.mp hx).2 _ (av hy) e⟩)
  exact eq ▸ inter_subset_right (s₁ := A) (s₂ := U)

lemma Conn.join (h : Conn G A) (t : Conn G B) {x y : ℕ} (hx : x ∈ A) (hy : y ∈ B)
    (e : G.Adj x y) : Conn G (A ∪ B) := by
  apply conn_of_closed ⟨x,mem_union_left _ hx⟩
  intro U sub ne cl
  obtain ⟨u,hu⟩ := ne
  have both : x ∈ U ∧ y ∈ U := by
    rcases mem_union.mp (sub hu) with a|b
    · have xi := h.inside subset_union_left cl a hu hx
      exact ⟨xi,cl _ xi _ (mem_union_right _ hy) e⟩
    · have yi := t.inside subset_union_right cl b hu hy
      exact ⟨cl _ yi _ (mem_union_left _ hx) e.symm,yi⟩
  exact Subset.antisymm sub (union_subset (h.inside subset_union_left cl hx both.1)
    (t.inside subset_union_right cl hy both.2))

lemma conn_one (G : Graph) (x : ℕ) : Conn G {x} := by
  refine conn_of_closed (by simp) ?_
  intro A sub ne _
  obtain ⟨a,ha⟩ := ne
  exact Subset.antisymm sub (singleton_subset_iff.mpr ((mem_singleton.mp (sub ha)) ▸ ha))

lemma conn_two {x y : ℕ} (e : G.Adj x y) : Conn G {x,y} := by
  simpa using (conn_one G x).join (conn_one G y) (mem_singleton_self _) (mem_singleton_self _) e

lemma Conn.attach (h : Conn G A) (av : A ⊆ V)
    (toA : ∀ i ∈ V \ A, ∃ v ∈ A, G.Adj i v) : Conn G V := by
  apply conn_of_closed (h.1.mono av)
  intro U sub ne cl
  obtain ⟨i,hi⟩ := ne
  have a : A ⊆ U := by
    by_cases t : i ∈ A
    · exact h.inside av cl t hi
    obtain ⟨v,hv,e⟩ := toA _ (mem_sdiff.mpr ⟨sub hi,t⟩)
    exact h.inside av cl hv (cl _ hi _ (av hv) e)
  apply Subset.antisymm sub
  intro j hj
  by_cases b : j ∈ A
  · exact a b
  obtain ⟨v,hv,e⟩ := toA _ (mem_sdiff.mpr ⟨hj,b⟩)
  exact cl _ (a hv) _ hj e.symm

/-- A simple edge matching covering precisely W. -/
def Paired (G : Graph) (W : VSet) : Prop :=
  ∃ P : Finset VSet, (∀ D ∈ P, ∃ x y, G.Adj x y ∧ D = {x,y}) ∧
    (∀ x, x ∈ W ↔ ∃ D ∈ P, x ∈ D) ∧
    ∀ D ∈ P, ∀ E ∈ P, ∀ x ∈ D, x ∈ E → D = E

lemma paired_of_inj {f : ℕ → ℕ} (d : Disjoint A B)
    (inj : Set.InjOn f ↑A) (good : ∀ i ∈ A, f i ∈ B ∧ G.Adj i (f i)) :
    Paired G (A ∪ A.image f) := by
  let pair := fun i => ({i, f i} : VSet)
  refine ⟨A.image pair,?_,?_,?_⟩
  · intro D hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact ⟨i, f i,(good _ hi).2,rfl⟩
  · intro x
    constructor
    · intro h
      rcases mem_union.mp h with a|b
      · exact ⟨_,mem_image_of_mem pair a,mem_insert_self _ _⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp b
      exact ⟨_,mem_image_of_mem pair hi,by simp [pair]⟩
    · rintro ⟨D,hd,hx⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      rcases mem_insert.mp hx with rfl|h
      · exact mem_union_left _ hi
      rw [mem_singleton.mp h]
      exact mem_union_right _ (mem_image_of_mem _ hi)
  · intro D hd E he x xd xe
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    apply congrArg pair
    simp only [pair,mem_insert,mem_singleton] at xd xe
    rcases xd with x1|x2 <;> rcases xe with x3|x4
    · exact x1.symm.trans x3
    · exact (disjoint_left.mp d hi ((x1.symm.trans x4).symm ▸ (good _ hj).1)).elim
    · exact (disjoint_left.mp d hj ((x3.symm.trans x2).symm ▸ (good _ hi).1)).elim
    · exact inj hi hj (x2.symm.trans x4)

lemma Paired.union (a : Paired G A) (b : Paired G B) (d : Disjoint A B) :
    Paired G (A ∪ B) := by
  obtain ⟨P,pe,pc,pu⟩ := a
  obtain ⟨Q,qe,qc,qu⟩ := b
  refine ⟨P ∪ Q,?_,?_,?_⟩
  · exact fun D h => (mem_union.mp h).elim (pe D) (qe D)
  · intro x
    simp only [mem_union,pc,qc]
    grind
  · intro D hd E he x xd xe
    rcases mem_union.mp hd with h1|h2 <;> rcases mem_union.mp he with h3|h4
    · exact pu _ h1 _ h3 _ xd xe
    · exact (disjoint_left.mp d ((pc x).mpr ⟨D,h1,xd⟩) ((qc x).mpr ⟨E,h4,xe⟩)).elim
    · exact (disjoint_left.mp d ((pc x).mpr ⟨E,h3,xe⟩) ((qc x).mpr ⟨D,h2,xd⟩)).elim
    · exact qu _ h2 _ h4 _ xd xe

def Removable (G : Graph) (V : VSet) : Prop :=
  ∃ U W : VSet, V = U ∪ W ∧ Disjoint U W ∧ Conn G U ∧
    ∃ x y, G.Adj x y ∧ W = {x,y}

lemma Paired.remove (pp : Paired G W) (h : Conn G V) (big : 2 < V.card)
    (cover : V = U ∪ W) (dis : Disjoint U W) (np : W.Nonempty)
    (base : U = ∅ ∨ Conn G U) : Removable G V := by
  obtain ⟨P,pe,pc,pu⟩ := pp
  have uv : U ⊆ V := cover.symm ▸ (subset_union_left : U ⊆ U ∪ W)
  have wv : W ⊆ V := cover.symm ▸ (subset_union_right : W ⊆ U ∪ W)
  have inW (D : VSet) (hd : D ∈ P) : D ⊆ W := fun x hx => (pc x).mpr ⟨D,hd,hx⟩
  let closed := fun A : VSet => ∀ D ∈ P, ∀ x ∈ D, x ∈ A → D ⊆ A
  let L := V.powerset.filter fun A => U ⊆ A ∧ A ≠ V ∧ Conn G A ∧ closed A
  have init : L.Nonempty := by
    rcases base with empty|con
    · obtain ⟨v,hv⟩ := np
      obtain ⟨D,hd,_⟩ := (pc v).mp hv
      obtain ⟨x,y,e,eq⟩ := pe _ hd
      have sz : D.card = 2 := by simp [eq,e.ne]
      have cd : Conn G D := eq.symm ▸ conn_two e
      refine ⟨D,mem_filter.mpr ⟨mem_powerset.mpr ((inW _ hd).trans wv),by simp [empty],
        fun eq' => by rw [eq'] at sz; omega, cd,?_⟩⟩
      intro E he a ha hD
      rw [pu E he D hd a ha hD]
    · obtain ⟨v,hv⟩ := np
      have not : U ≠ V := fun eq => disjoint_left.mp dis (eq.symm ▸ wv hv) hv
      exact ⟨U,mem_filter.mpr ⟨mem_powerset.mpr uv,Subset.rfl,not,con,
        fun D hd _ ha hU => (disjoint_left.mp dis hU (inW _ hd ha)).elim⟩⟩
  obtain ⟨A,ha,maxa⟩ := L.exists_max_image Finset.card init
  obtain ⟨a,ua,ne,ca,cl⟩ := mem_filter.mp ha
  have av := mem_powerset.mp a
  obtain ⟨x,hx,y,hy,e⟩ := h.2 A av ca.1 ne
  obtain ⟨yv,yn⟩ := mem_sdiff.mp hy
  have yw : y ∈ W := (mem_union.mp (cover ▸ yv : y ∈ U ∪ W)).resolve_left (fun yu => yn (ua yu))
  obtain ⟨D,hd,yd⟩ := (pc y).mp yw
  have da : Disjoint A D := disjoint_left.mpr fun z za zd => yn (cl _ hd z zd za yd)
  have dv := (inW D hd).trans wv
  obtain ⟨x',y',e',de⟩ := pe _ hd
  have cd : Conn G D := de.symm ▸ conn_two e'
  have all : A ∪ D = V := by
    by_contra no
    have more : A ∪ D ∈ L := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset av dv),ua.trans subset_union_left,
        no, ca.join cd hx yd e, ?_⟩
      intro E he z ze hz
      rcases mem_union.mp hz with za|zd
      · exact (cl _ he _ ze za).trans subset_union_left
      rw [pu E he D hd z ze zd]
      exact subset_union_right
    exact (card_lt_card (show A ⊂ A ∪ D from ⟨subset_union_left,fun sub =>
      yn (sub (mem_union_right _ yd))⟩)).not_ge (maxa _ more)
  exact ⟨A,D,all.symm,da,ca,x',y',e',de⟩

lemma Removable.step (h : Removable G V) (con : Conn G V)
    (ih : ∀ U : VSet, U.card < V.card → Conn G U → Fits U.card (F G U)) :
    Fits V.card (F G V) := by
  obtain ⟨A,B,rfl,d,ca,x,y,e,rfl⟩ := h
  have size : ({x,y}:VSet).card = 2 := by simp [e.ne]
  have large : (A ∪ {x,y}).card = A.card+2 := by rw [card_union_of_disjoint d,size]
  have ab : A ≠ A ∪ {x,y} := fun h => by have := congrArg card h; omega
  obtain ⟨a,ha,b,hb,adj⟩ := con.2 A subset_union_left ca.1 ab
  have sub : b ∈ ({x,y}:VSet) := (mem_union.mp (mem_sdiff.mp hb).1).resolve_left (mem_sdiff.mp hb).2
  have maxone : ∀ T ⊆ ({x,y}:VSet), Ind G T → T.card ≤ 1 := by
    intro T t it
    by_contra! gt
    have eq := eq_of_subset_of_card_le t (by omega)
    subst T
    exact it (by simp) (by simp) e
  have l := projection_edge d maxone ha sub adj
  rw [size] at l
  rw [large]
  exact (ih A (by omega) ca).two_more.weaken (by change (F G A + 1) * 2 ≤ F G (A ∪ {x,y}) at l; omega)

end GraphTerms
