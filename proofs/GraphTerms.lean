import GraphTerms.Construction
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin

/-!
OEIS A402716, Paweł Kwaczyński, 25 November 2026.
The vertices of a graph are any n distinct natural labels. Only edges
whose two endpoints lie in that finite vertex set are used. Conn tests
connectedness by the nontrivial cuts of that set. See GraphTerms.Boolean
for the edge product and the unique coefficients modulo idempotence.
-/
noncomputable section
open Finset
open scoped Classical
namespace GraphTerms

def outcomes (n : ℕ) : Set ℕ :=
  {b | ∃ (G : Graph) (V : VSet), V.card = n ∧ Conn G V ∧ b = terms G V}

def formula (n : ℕ) : Set ℕ :=
  {b | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ l : Fin k → ℕ, ∑ i, l i = n-k ∧
    b = 2^k - k - 1 + 2^(k-1) * ∑ i, (2^l i-1)}

lemma off_one (k a : ℕ) :
    2^k - k - 1 + 2^(k-1)*a + 1 = 2^k - k + 2^(k-1)*a := by
  have h : k < 2^k := Nat.lt_two_pow_self
  omega

lemma numbered (C : VSet) (f : ℕ → ℕ) :
    ∑ i : Fin C.card, f (C.orderIsoOfFin rfl i).val = ∑ i ∈ C, f i := by
  rw [← sum_attach C f,attach_eq_univ]
  exact Fintype.sum_equiv (C.orderIsoOfFin rfl).toEquiv _ _ (fun _ => rfl)

lemma lower_formula {n b : ℕ} (hb : b ∈ outcomes n) : ∃ a ∈ formula n, a ≤ b := by
  obtain ⟨G,V,rfl,con,rfl⟩ := hb
  obtain ⟨C,l,ne,ord,hcost,_⟩ := lower con
  let g := fun i : Fin C.card => l (C.orderIsoOfFin rfl i).val
  refine ⟨cost C l - 1, ⟨C.card,card_pos.mpr ne,by omega,g,?_,?_⟩,?_⟩
  · unfold g
    rw [numbered]
    omega
  · change cost C l - 1 = 2^C.card - C.card - 1 +
      2^(C.card-1) * ∑ i : Fin C.card, (fun j => 2^l j-1) (C.orderIsoOfFin rfl i).val
    rw [numbered C (fun j => 2^l j-1),cost]
    have := off_one C.card (∑ i ∈ C, (2^l i-1))
    omega
  · rw [←terms_add_one] at hcost
    omega

theorem formula_realized {n b : ℕ} (hb : b ∈ formula n) : b ∈ outcomes n := by
  obtain ⟨k,hk,kn,l,hl,rfl⟩ := hb
  let g := fun i : ℕ => if hi : i < k then l ⟨i,hi⟩ else 0
  have e (i : Fin k) : g i.val = l i := by simp [g,i.isLt]
  have pos : (range k).Nonempty := ⟨0,mem_range.mpr hk⟩
  obtain ⟨G,V,hc,sz,eF⟩ := realize pos g
  rw [card_range,sum_range] at sz
  simp_rw [e] at sz
  refine ⟨G,V,by omega,hc,?_⟩
  rw [←terms_add_one,cost,card_range,sum_range] at eF
  simp_rw [e] at eF
  have := off_one k (∑ i, (2^l i-1))
  omega

/-- Both sets of nonnegative integers have the same attained minimum
for every positive order. The upper comparison admits zero leaf counts. -/
theorem answer (n : ℕ) (hn : 1 ≤ n) :
    ∃ b, IsLeast (outcomes n) b ∧ IsLeast (formula n) b := by
  have ex : ∃ b, b ∈ formula n := by
    refine ⟨_,1,le_rfl,hn,fun _ => n-1,?_,rfl⟩
    simp
  let b := Nat.find ex
  have mem : b ∈ formula n := Nat.find_spec ex
  have least : ∀ a ∈ formula n, b ≤ a := fun _ h => Nat.find_min' ex h
  refine ⟨b,⟨formula_realized mem,?_⟩,⟨mem,fun _ h => least _ h⟩⟩
  intro a ha
  obtain ⟨c,hc,ca⟩ := lower_formula ha
  exact (least _ hc).trans ca

#print axioms answer
#print axioms expansion
#print axioms unique_coeff
end GraphTerms
