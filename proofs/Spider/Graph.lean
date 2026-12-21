import Spider.Election
import Spider.Symmetry

namespace Spider
open Finset
open scoped Classical
noncomputable section

/-- The center is none. The vertex some (i,j) is at distance j+1 on arm i. -/
abbrev Node (k : ℕ) := Option (Fin k × ℕ)
variable {k : ℕ}

def adjacent : Node k → Node k → Prop
  | none, none => False
  | some (_,d), none => d = 0
  | none, some (_,d) => d = 0
  | some (i,d), some (j,e) => i = j ∧ (d+1=e ∨ e+1=d)

def web (k : ℕ) : SimpleGraph (Node k) where
  Adj := adjacent
  symm := ⟨by
    rintro (_|⟨i,d⟩) (_|⟨j,e⟩) <;> simp [adjacent]
    grind⟩
  loopless := ⟨by
    rintro (_|⟨i,d⟩) <;> simp [adjacent]⟩

def ray (i : Fin k) : ℕ → Node k
  | 0 => none
  | j+1 => some (i,j)

lemma ray_chain (i : Fin k) : Chain (web k) (ray i) := by
  constructor
  · rintro (_|a) (_|b) h <;> simp [ray] at h ⊢
    assumption
  · rintro (_|a) (_|b) <;> simp [ray,web,adjacent]

def points (a : State k) (i : Fin k) := (range (a i)).image (fun j => some (i,j))
def nodes (a : State k) : Finset (Node k) := insert none (univ.biUnion (points a))
def tip (a : State k) (i : Fin k) : Node k := some (i,a i-1)

@[simp] lemma center_mem (a : State k) : none ∈ nodes a := mem_insert_self _ _
@[simp] lemma node_mem (a : State k) (i : Fin k) (j : ℕ) :
    some (i,j) ∈ nodes a ↔ j < a i := by simp [nodes,points]

lemma ray_mem (a : State k) (i : Fin k) (r : ℕ) : ray i r ∈ nodes a ↔ r ≤ a i := by
  cases r <;> simp [ray]

lemma nodes_count (a : State k) : (nodes a).card = mass a + 1 := by
  have sep : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (points a) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨r,_,rfl⟩ := mem_image.mp hi
    obtain ⟨s,_,eq⟩ := mem_image.mp hj
    simp at eq
    exact ne eq.1.symm
  rw [nodes,card_insert_of_notMem (by simp [points]),card_biUnion sep]
  have eq (i : Fin k) : (points a i).card = a i := by
    rw [points,card_image_of_injective _ (by intro i j h;simpa using h),card_range]
  simp only [eq,mass]

lemma tip_inj (a : State k) : Function.Injective (tip a) := by
  intro i j h
  simp only [tip,Option.some.injEq,Prod.mk.injEq] at h
  exact h.1

lemma cut_nodes (a : State k) (i : Fin k) (live : i ∈ active a) :
    (nodes a).erase (tip a i) = nodes (cut a i) := by
  have := mem_active.mp live
  ext x
  rcases x with _|⟨b,d⟩
  · simp [tip]
  · by_cases e : b = i
    · subst b
      simp [tip];omega
    · simp [tip,e,cut_other _ e]

lemma nbrs (i : Fin k) (d : ℕ) (y : Node k) :
    (web k).Adj (some (i,d)) y ↔ y = ray i d ∨ y = some (i,d+1) := by
  rcases y with _|⟨j,e⟩ <;> cases d <;> simp [web,adjacent,ray] <;> grind

lemma root_degree (a : State k) :
    ((nodes a).filter (fun v => (web k).Adj none v)).card = (active a).card := by
  let f := fun i : Fin k => some (i,(0:ℕ))
  have eq : (nodes a).filter (fun v => (web k).Adj none v) = (active a).image f := by
    ext v
    rw [mem_filter]
    rcases v with _|⟨j,r⟩ <;> simp [web,adjacent,f]
    omega
  rw [eq,card_image_of_injective _ (show Function.Injective f by intro i j h;simpa [f] using h)]

lemma web_leaves {a : State k} (big : 1 < (active a).card) :
    leaves (web k) (nodes a) = (active a).image (tip a) := by
  ext x
  rw [leaves,mem_filter]
  rcases x with _|⟨i,d⟩
  · have no : ¬ ∃! y, y ∈ nodes a ∧ (web k).Adj none y := by
      rintro ⟨y,_,uniq⟩
      obtain ⟨i,j,hi,hj,ne⟩ := one_lt_card_iff.mp big
      have e := (uniq (some (i,0)) ⟨(node_mem _ _ _).mpr (mem_active.mp hi),rfl⟩).trans
        (uniq (some (j,0)) ⟨(node_mem _ _ _).mpr (mem_active.mp hj),rfl⟩).symm
      exact ne (Prod.mk.inj (Option.some.inj e)).1
    simp [no,tip]
  · simp only [mem_image,tip,Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨h,y,_,uniq⟩
      have lt := (node_mem _ _ _).mp h
      have e : d = a i-1 := by
        by_contra n
        have x1 := uniq (ray i d) ⟨(ray_mem _ _ _).mpr (by omega),(nbrs _ _ _).mpr (Or.inl rfl)⟩
        have x2 := uniq (some (i,d+1)) ⟨(node_mem _ _ _).mpr (by omega),
          (nbrs _ _ _).mpr (Or.inr rfl)⟩
        have q : ray i d = ray i (d+2) := x1.trans x2.symm
        exact (by omega : d ≠ d+2) ((ray_chain i).1 q)
      exact ⟨i,mem_active.mpr (by omega),rfl,e.symm⟩
    · rintro ⟨j,hj,rfl,rfl⟩
      have lt := mem_active.mp hj
      refine ⟨(node_mem _ _ _).mpr (by omega),ray j (a j-1),
        ⟨(ray_mem _ _ _).mpr (by omega),(nbrs _ _ _).mpr (Or.inl rfl)⟩,?_⟩
      rintro y ⟨hy,ey⟩
      rcases (nbrs _ _ _).mp ey with e|e
      · exact e
      subst y
      have := (node_mem _ _ _).mp hy
      omega

lemma single_nodes {a : State k} {i : Fin k} (h : ∀ j, j ≠ i → a j = 0) :
    nodes a = seg (ray i) (a i) := by
  ext x
  rcases x with _|⟨j,d⟩
  · exact iff_of_true (center_mem a) (((ray_chain i).mem 0 _).mpr (Nat.zero_le _))
  by_cases e : j = i
  · subst j
    rw [node_mem]
    change d < a i ↔ ray i (d+1) ∈ _
    rw [(ray_chain i).mem]
    omega
  · rw [node_mem,h j e]
    constructor
    · omega
    · intro s
      obtain ⟨r,_,hr⟩ := mem_image.mp s
      cases r <;> simp [ray,Ne.symm e] at hr

lemma web_step {a : State k} (big : 1 < (active a).card) (x : Node k) :
    elect (web k) (nodes a) x =
    (∑ j ∈ active a, elect (web k) (nodes (cut a j)) x) / (active a).card := by
  have s := active_le_mass a
  rw [elect_step (by rw [nodes_count];omega),web_leaves big,card_image_of_injective _ (tip_inj a),
    sum_image (tip_inj a).injOn]
  congr 1
  exact sum_congr rfl (fun i hi => by rw [cut_nodes _ _ hi])

end
end Spider
