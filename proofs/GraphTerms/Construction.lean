import GraphTerms.Lower

noncomputable section
open Finset
open scoped Classical
namespace GraphTerms

variable {C I : VSet} {p l : ℕ → ℕ} {G : Graph}

def cliqueGraph (C I : VSet) (p : ℕ → ℕ) : Graph where
  Adj u v := u ≠ v ∧ ((u ∈ C ∧ v ∈ C) ∨ (u ∈ I ∧ p u = v) ∨ (v ∈ I ∧ p v = u))
  symm := ⟨by
    intro u v e
    exact ⟨e.1.symm,by tauto⟩⟩
  loopless := ⟨fun _ e => e.1 rfl⟩

lemma Complete.connected (h : Complete G C) (ne : C.Nonempty) : Conn G C := by
  refine conn_of_closed ne ?_
  intro A ac pos cl
  obtain ⟨a,ha⟩ := pos
  refine Subset.antisymm ac ?_
  intro v hv
  by_cases e : a = v
  · exact e ▸ ha
  exact cl a ha v hv (h (ac ha) hv e)

lemma realize_groups (nc : C.Nonempty) (d : Disjoint C I)
    (into : ∀ i ∈ I, p i ∈ C) (sz : ∀ v ∈ C, sizes I p v = l v) :
    ∃ G : Graph, Conn G (C ∪ I) ∧ (C ∪ I).card = C.card + ∑ v ∈ C, l v ∧
      F G (C ∪ I) = cost C l := by
  let G := cliqueGraph C I p
  have hc : Complete G C := fun _ hu _ hv e => ⟨e,Or.inl ⟨hu,hv⟩⟩
  have ind : Ind G I := by
    intro i hi j hj e
    rcases e.2 with a|b|c
    · exact disjoint_left.mp d a.1 hi
    · exact disjoint_left.mp d (b.2 ▸ into _ hi) hj
    · exact disjoint_left.mp d (c.2 ▸ into _ hj) hi
  have link : ∀ i ∈ I, ∀ v ∈ C, G.Adj i v ↔ p i = v := by
    intro i hi v hv
    have n : i ∉ C := fun h => disjoint_left.mp d h hi
    have m : v ∉ I := disjoint_left.mp d hv
    have ne : i ≠ v := fun e => n (e.symm ▸ hv)
    change (i ≠ v ∧ ((i ∈ C ∧ v ∈ C) ∨ (i ∈ I ∧ p i = v) ∨ (v ∈ I ∧ p v = i))) ↔ _
    simp [hi,hv,n,m,ne]
  refine ⟨G,?_,?_,?_⟩
  · apply (hc.connected nc).attach subset_union_left
    intro i hi
    have t := (mem_union.mp (mem_sdiff.mp hi).1).resolve_left (mem_sdiff.mp hi).2
    exact ⟨p i,into _ t,(link _ t _ (into _ t)).mpr rfl⟩
  · have e : I.card = ∑ v ∈ C, sizes I p v :=
      card_eq_sum_card_fiberwise (f := p) (s := I) (t := C) into
    rw [card_union_of_disjoint d,e,sum_congr rfl sz]
  · rw [clique_leaves d hc ind into link]
    unfold cost
    rw [sum_congr (s₁ := C) rfl (fun i hi =>
      show 2^sizes I p i - 1 = 2^l i - 1 by rw [sz i hi])]

/-- All weak compositions are realized, including those with zero parts. -/
theorem realize (nc : C.Nonempty) (l : ℕ → ℕ) :
    ∃ (G : Graph) (V : VSet), Conn G V ∧ V.card = C.card + ∑ v ∈ C, l v ∧
      F G V = cost C l := by
  let o := C.sup id + 1
  let tag := fun v j => o + Nat.pair v j
  let p := fun i : ℕ => (Nat.unpair (i-o)).1
  let group := fun v => (range (l v)).image (tag v)
  let I := C.biUnion group
  have pt (v j : ℕ) : p (tag v j) = v := by simp [p,tag]
  have repr (i : ℕ) (hi : i ∈ I) : ∃ v ∈ C, ∃ j ∈ range (l v), tag v j = i := by
    obtain ⟨v,hv,t⟩ := mem_biUnion.mp hi
    exact ⟨v,hv,mem_image.mp t⟩
  have dis : Disjoint C I := by
    refine disjoint_left.mpr ?_
    intro i ic ii
    obtain ⟨v,_,j,_,e⟩ := repr i ii
    have t : i ≤ C.sup id := le_sup (f := id) ic
    unfold tag o at e
    omega
  have into : ∀ i ∈ I, p i ∈ C := by
    intro i hi
    obtain ⟨v,hv,j,_,rfl⟩ := repr i hi
    rw [pt]; exact hv
  have sz : ∀ v ∈ C, sizes I p v = l v := by
    intro v hv
    have eq : bucket I p v = group v := by
      ext i
      constructor
      · intro hi
        obtain ⟨ii,piv⟩ := mem_filter.mp hi
        obtain ⟨u,_,j,hj,rfl⟩ := repr i ii
        rw [pt] at piv
        subst u
        exact mem_image_of_mem _ hj
      · intro hi
        refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨v,hv,hi⟩,?_⟩
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        exact pt _ _
    have inj : Function.Injective (tag v) := by
      intro i j e
      exact (Nat.pair_eq_pair.mp (Nat.add_left_cancel e)).2
    rw [sizes,eq,show group v = (range (l v)).image (tag v) by rfl,
        card_image_of_injective _ inj,card_range]
  obtain ⟨G,c,n,f⟩ := realize_groups nc dis into sz
  exact ⟨G,C ∪ I,c,n,f⟩

end GraphTerms
