import GraphTerms.Core

noncomputable section
open Finset
open scoped Classical
namespace GraphTerms

/-- A constructive upper comparison with the clique-and-leaves formula.
Only the witnesses produced by the induction have the extra positivity
property. The final minimization allows all nonnegative leaf counts. -/
def Fits (n b : ℕ) : Prop :=
  ∃ (C : VSet) (l : ℕ → ℕ), C.Nonempty ∧ C.card + ∑ i ∈ C, l i = n ∧
    cost C l ≤ b ∧ (C.card = 1 ∨ ∀ i ∈ C, 1 ≤ l i)

variable {n b c : ℕ} {C : VSet} {l : ℕ → ℕ}

lemma Fits.weaken (h : Fits n b) (le : b ≤ c) : Fits n c := by
  obtain ⟨C,l,p,e,h,k⟩ := h
  exact ⟨C,l,p,e,h.trans le,k⟩

lemma fit_one (a : ℕ) : Fits (1+a) (2^a) := by
  refine ⟨{0},fun _ => a,by simp,by simp,?_,Or.inl (by simp)⟩
  have := Nat.pow_pos (n := a) (show 0 < 2 by decide)
  simp [cost]
  omega

lemma fit_two {a : ℕ} (pa : 1 ≤ a) : Fits (2+(a+1)) (2*2^a+2) := by
  refine ⟨{0,1},fun i => if i = 0 then a else 1, by simp, by simp,?_,
    Or.inr (by simp [pa])⟩
  have : 0 < 2^a := Nat.pow_pos (by decide)
  norm_num [cost]
  omega

lemma inc_one {a : ℕ} (ha : a ∈ C) :
    (∑ i ∈ C, (l i + if i = a then 1 else 0)) = (∑ i ∈ C, l i) + 1 := by
  rw [sum_add_distrib, sum_ite_eq',ite_eq_left ha]

lemma inc_cost {a : ℕ} (ha : a ∈ C) :
    (∑ i ∈ C, (2^(l i + if i = a then 1 else 0)-1)) =
    (∑ i ∈ C, (2^l i-1)) + 2^l a := by
  have eq (i : ℕ) :
      2^(l i + if i = a then 1 else 0)-1 = (2^l i-1) + if i = a then 2^l i else 0 := by
    by_cases hi : i = a
    · have : 0 < 2^l i := Nat.pow_pos (by decide)
      rw [ite_eq_left hi,ite_eq_left hi,pow_succ]
      omega
    simp [hi]
  simp_rw [eq,sum_add_distrib,sum_ite_eq',ite_eq_left ha]

lemma fit_more (h : 2 ≤ C.card) (pos : ∀ i ∈ C, 1 ≤ l i) :
    Fits (C.card + ∑ i ∈ C, l i + 2) (2*cost C l + 2) := by
  obtain ⟨a,b,ha,hb,ne⟩ := one_lt_card_iff.mp h
  let l₁ := fun i => l i + if i = a then 1 else 0
  let l₂ := fun i => l₁ i + if i = b then 1 else 0
  refine ⟨C,l₂,⟨a,ha⟩,?_,?_,Or.inr (fun i hi => by
    have := pos i hi; unfold l₂ l₁; omega)⟩
  · unfold l₂
    rw [inc_one hb]
    unfold l₁
    rw [inc_one ha]
    omega
  let P := fun i => 2^l i - 1
  have lb : C.card + (2^l a - 2) + (2^l b - 2) ≤ ∑ i ∈ C, P i := by
    have pos' (i : ℕ) (hi : i ∈ C) : 2 ≤ 2^l i := by
      exact Nat.pow_le_pow_right (show 0 < 2 by decide) (pos _ hi)
    have pa := pos' a ha
    have pb := pos' b hb
    have hb' := mem_erase.mpr ⟨Ne.symm ne,hb⟩
    have t : ((C.erase a).erase b).card ≤ ∑ i ∈ (C.erase a).erase b, P i := by
      simpa using (sum_le_sum (s := (C.erase a).erase b)
        (f := fun _ => 1) (g := P) (fun i hi => by
          have := pos' i (mem_of_mem_erase (mem_of_mem_erase hi)); unfold P; omega))
    rw [card_erase_of_mem hb',card_erase_of_mem ha] at t
    rw [←add_sum_erase C P ha,←add_sum_erase (C.erase a) P hb']
    unfold P at *
    omega
  have p₁ : 2 ≤ 2^l a := Nat.pow_le_pow_right (show 0 < 2 by decide) (pos _ ha)
  have p₂ : 2 ≤ 2^l b := Nat.pow_le_pow_right (show 0 < 2 by decide) (pos _ hb)
  have t : 2^l a + 2^l b + (C.card - 2) ≤ (∑ i ∈ C, P i) + 2 := by omega
  have hp : 1 ≤ 2^(C.card-1) := Nat.pow_pos (by decide)
  have r := Nat.mul_le_mul_left (2^(C.card-1)) t
  rw [Nat.mul_add, Nat.mul_add (2^(C.card-1)) (∑ i ∈ C, P i), ←pow_split (by omega)] at r
  have extra := Nat.le_mul_of_pos_left (C.card-2) hp
  have big : C.card < 2^C.card := Nat.lt_two_pow_self
  unfold cost l₂
  rw [inc_cost hb]
  have eb : l₁ b = l b := by simp [l₁,ne.symm]
  rw [eb]
  unfold l₁
  rw [inc_cost ha,Nat.mul_add,Nat.mul_add]
  rw [Nat.mul_add] at r
  unfold P at r
  omega

lemma Fits.two_more (h : Fits n b) : Fits (n+2) (2*b+2) := by
  obtain ⟨C,l,ne,rfl,le,h⟩ := h
  by_cases one : C.card = 1
  · obtain ⟨v,rfl⟩ := card_eq_one.mp one
    simp only [card_singleton,sum_singleton] at *
    have pa : 0 < 2^(l v) := Nat.pow_pos (by decide)
    norm_num [cost] at le
    by_cases pos : 1 ≤ l v
    · rw [show 1+l v+2 = 2+(l v+1) by omega]
      exact (fit_two pos).weaken (by omega)
    · rw [show 1+l v+2 = 1+2 by omega]
      exact (fit_one 2).weaken (by omega)
  have := card_pos.mpr ne
  exact (fit_more (by omega) (h.resolve_left one)).weaken (by omega)

lemma Fits.pad (h : Fits n b) (t : ℕ) (enough : 2^t*(b+2) ≤ c+2) : Fits (n+2*t) c := by
  induction t generalizing c with
  | zero =>
    simp only [pow_zero,one_mul] at enough
    simpa using h.weaken (show b ≤ c by omega)
  | succ t ih =>
    have pow : 1 ≤ 2^t := Nat.pow_pos (by decide)
    have step : 2 ≤ 2^t*(b+2) := (show 2 ≤ b+2 by omega).trans (Nat.le_mul_of_pos_left _ pow)
    rw [pow_succ, Nat.mul_right_comm] at enough
    have prev := ih (c := 2^t*(b+2)-2) (by omega)
    rw [show n+2*(t+1) = n+2*t+2 by omega]
    exact prev.two_more.weaken (by omega)

end GraphTerms
