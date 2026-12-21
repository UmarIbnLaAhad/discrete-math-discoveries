import GraphTerms.Divide

noncomputable section
open Finset
open scoped Classical
namespace GraphTerms

variable {L : VSet} {l : ℕ → ℕ}

lemma qs_ge (h : ∀ i ∈ L, 2 ≤ l i) : L.card ≤ qs L l := by
  have p (i : ℕ) (hi : i ∈ L) : 1 ≤ q l i := by
    have hi' := h _ hi
    have : 2^1 ≤ 2^(l i-1) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold q
    omega
  simpa [qs] using (sum_le_sum (s := L) p)

lemma even_cost (ne : L.Nonempty) (h : ∀ i ∈ L, 2 ≤ l i) :
    Fits (orderOfGroups L l) (cost L l) ∧
    cost L l + 2 ≤ 2^(L.card+1)*(1+qs L l) := by
  have pos (i) (hi : i ∈ L) : 1 ≤ l i := Nat.le_trans (by decide) (h _ hi)
  refine ⟨⟨L,l,ne,rfl,le_rfl,Or.inr pos⟩,?_⟩
  have co := cost_eq ne pos
  have hp : 1 ≤ 2^(L.card-1) := Nat.pow_pos (by decide)
  have mul := Nat.mul_le_mul_left (2^(L.card-1)) (qs_ge h)
  change cost L l + L.card = 2^L.card*(1+qs L l)+_ at co
  rw [pow_succ]
  rw [pow_split (card_pos.mpr ne)] at co ⊢
  nlinarith only [co,mul,hp,Nat.zero_le L.card,Nat.zero_le (2^(L.card-1) * qs L l)]

lemma odd_cost (ne : L.Nonempty) (h : ∀ i ∈ L, 2 ≤ l i) :
    ∃ b, Fits (orderOfGroups L l+1) b ∧ b+2 ≤ 2^(L.card+1)*(1+qs L l) := by
  by_cases one : L.card = 1
  · obtain ⟨v,rfl⟩ := card_eq_one.mp one
    have hv := h v (mem_singleton_self v)
    have t := fit_two (a := l v-1) (by omega)
    have eq : orderOfGroups {v} l + 1 = 2 + (l v-1+1) := by
      simp [orderOfGroups]
      omega
    rw [eq]
    refine ⟨_,t,?_⟩
    have : 2^1 ≤ 2^(l v-1) := Nat.pow_le_pow_right (by decide) (by omega)
    simp [qs,q]
    omega
  have two : 2 ≤ L.card := by have := card_pos.mpr ne; omega
  obtain ⟨v,hv⟩ := ne
  let g := fun i => l i + if i = v then 1 else 0
  have pos (i) (hi : i ∈ L) : 1 ≤ l i := Nat.le_trans (by decide) (h _ hi)
  have fit : Fits (orderOfGroups L l+1) (cost L g) := by
    refine ⟨L,g,⟨v,hv⟩,?_,le_rfl,Or.inr ?_⟩
    · unfold orderOfGroups g
      rw [inc_one hv, add_assoc]
    · intro i hi
      exact (pos i hi).trans (Nat.le_add_right _ _)
  refine ⟨_,fit,?_⟩
  have eq : cost L g = cost L l + 2^(L.card-1) * 2^l v := by
    unfold cost g
    rw [inc_cost hv, mul_add,add_assoc]
  have sum : L.card-1 + q l v ≤ qs L l := by
    have small := qs_ge (L := L.erase v) (l := l)
      (fun i hi => h _ (mem_of_mem_erase hi))
    rw [card_erase_of_mem hv] at small
    unfold qs at *
    rw [←sum_erase_add _ _ hv]
    exact Nat.add_le_add_right small _
  have p : 2^l v = 2*q l v+2 := by
    have := q_formula (pos v hv)
    have : 0 < 2^l v := Nat.pow_pos (by decide)
    omega
  have co := cost_eq (show L.Nonempty from ⟨v,hv⟩) pos
  change cost L l + L.card = 2^L.card*(1+qs L l)+_ at co
  have p₁ := Nat.mul_le_mul_left (2^(L.card-1)) (show L.card + 2*q l v ≤ 2*qs L l by omega)
  rw [eq,p,pow_succ]
  rw [pow_split (show 0 < L.card by omega)] at co ⊢
  nlinarith only [co,p₁,two]

end GraphTerms
