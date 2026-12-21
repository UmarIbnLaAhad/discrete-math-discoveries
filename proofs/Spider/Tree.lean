import Spider.Graph

namespace Spider
open Finset
open scoped Classical
noncomputable section

variable {k : ℕ}

abbrev finiteWeb (a : State k) := (web k).induce (↑(nodes a) : Set (Node k))
def center (a : State k) : nodes a := ⟨none, center_mem a⟩

lemma web_connected (a : State k) : (finiteWeb a).Connected := by
  have up (i : Fin k) (r : ℕ) (h : r ≤ a i) :
      (finiteWeb a).Reachable (center a) ⟨ray i r, (ray_mem a i r).mpr h⟩ := by
    induction r with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ r ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      exact ((ray_chain i).2 r (r+1)).mpr (Or.inl rfl)
  have reach (v : nodes a) : (finiteWeb a).Reachable (center a) v := by
    rcases v with ⟨_|⟨i,d⟩,hv⟩
    · exact SimpleGraph.Reachable.refl _
    · exact up i (d+1) ((node_mem a i d).mp hv)
  have : Nonempty (nodes a) := ⟨center a⟩
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

def parent : Node k → Node k
  | none => none
  | some (i,d) => ray i d

lemma web_orient (x y : Node k) (e : (web k).Adj x y) :
    (x ≠ none ∧ parent x = y) ∨ (y ≠ none ∧ parent y = x) := by
  rcases x with _|⟨i,d⟩
  · rcases y with _|⟨j,m⟩
    · exact (e.ne rfl).elim
    · have : m = 0 := e
      subst m
      exact Or.inr ⟨by simp,rfl⟩
  · rcases (nbrs i d y).mp e with h|h
    · exact Or.inl ⟨by simp,h.symm⟩
    · subst y
      exact Or.inr ⟨by simp,rfl⟩

lemma parent_in {a : State k} {x : Node k} (h : x ∈ (nodes a).erase none) :
    parent x ∈ nodes a ∧ (web k).Adj x (parent x) := by
  obtain ⟨ne,hx⟩ := mem_erase.mp h
  rcases x with _|⟨i,d⟩
  · exact (ne rfl).elim
  · exact ⟨(ray_mem _ _ _).mpr ((node_mem _ _ _).mp hx).le,
      (nbrs _ _ _).mpr (Or.inl rfl)⟩

/-- Assign each noncentral vertex its single edge in the direction of the center. -/
theorem web_tree (a : State k) : (finiteWeb a).IsTree := by
  let D := (nodes a).erase none
  let child := fun x : D => (⟨x.val,(mem_erase.mp x.property).2⟩ : nodes a)
  let pred := fun x : D => (⟨parent x.val,(parent_in x.property).1⟩ : nodes a)
  let edge := fun x : D => (⟨s(child x,pred x), (finiteWeb a).mem_edgeSet.mpr
    (parent_in x.property).2⟩ : (finiteWeb a).edgeSet)
  have sur : Function.Surjective edge := by
    rintro ⟨E,e⟩
    induction E using Sym2.inductionOn with
    | _ u v =>
      have adj : (web k).Adj u.val v.val := (finiteWeb a).mem_edgeSet.mp e
      rcases web_orient _ _ adj with h|h
      · let x : D := ⟨u.val,mem_erase.mpr ⟨h.1,u.property⟩⟩
        have hp : pred x = v := Subtype.ext h.2
        refine ⟨x,Subtype.ext ?_⟩
        change s(child x,pred x) = s(u,v)
        rw [hp]
        rfl
      · let x : D := ⟨v.val,mem_erase.mpr ⟨h.1,v.property⟩⟩
        have hp : pred x = u := Subtype.ext h.2
        refine ⟨x,Subtype.ext ?_⟩
        change s(child x,pred x) = s(u,v)
        rw [hp,Sym2.eq_swap]
        rfl
  have le := Nat.card_le_card_of_surjective edge sur
  have n : Nat.card D + 1 = Nat.card (nodes a) := by
    have card (S : Finset (Node k)) : Nat.card S = S.card := by simp [Nat.card_eq_fintype_card]
    rw [card,card]
    unfold D
    rw [card_erase_of_mem (center_mem a),nodes_count]
    omega
  have connected := web_connected a
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨connected,le_antisymm ?_
    (connected.card_vert_le_card_edgeSet_add_one)⟩
  exact (Nat.add_le_add_right le 1).trans_eq n

/-- The one-arm construction supplies the comparison path on m+1 vertices. -/
theorem one_arm (m : ℕ) : nodes (full 1 m) = seg (ray (0:Fin 1)) m :=
  single_nodes (a := full 1 m) (i := 0) (fun _ d => (d (Subsingleton.elim _ _)).elim)

end
end Spider
