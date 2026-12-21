import Spider.Binomial
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Spider
open Finset
open scoped Classical
noncomputable section

variable {α : Type} [DecidableEq α]

/-- Exactly one neighbor in the current induced subgraph. -/
def leaves (G : SimpleGraph α) (S : Finset α) :=
  S.filter (fun x => ∃! y, y ∈ S ∧ G.Adj x y)

def elect (G : SimpleGraph α) (S : Finset α) (x : α) : ℚ :=
  if 1 < S.card then
    (∑ z ∈ (leaves G S).attach, elect G (S.erase z.val) x) / (leaves G S).card
  else if x ∈ S then 1 else 0
termination_by S.card
decreasing_by exact card_erase_lt_of_mem (mem_filter.mp z.property).1

def collision (G : SimpleGraph α) (S : Finset α) : ℚ :=
  ∑ x ∈ S, (elect G S x)^2

variable {G : SimpleGraph α} {S : Finset α} {x : α}

lemma elect_step (h : 1 < S.card) (G : SimpleGraph α) (x : α) :
    elect G S x = (∑ z ∈ leaves G S, elect G (S.erase z) x) / (leaves G S).card := by
  rw [elect,ite_eq_left h,sum_attach (leaves G S) (fun z => elect G (S.erase z) x)]

lemma elect_sing (G : SimpleGraph α) (x y : α) :
    elect G {y} x = if x = y then 1 else 0 := by
  rw [elect]
  simp

lemma elect_out (G : SimpleGraph α) (h : x ∉ S) : elect G S x = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [elect]
    split
    · rw [sum_eq_zero,zero_div]
      intro z _
      exact ih _ (erase_ssubset (mem_filter.mp z.property).1) (notMem_mono (erase_subset _ _) h)
    · rfl

lemma elect_nn (G : SimpleGraph α) (S : Finset α) (x : α) : 0 ≤ elect G S x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [elect]
    split
    · exact div_nonneg (sum_nonneg fun z _ => ih _ (erase_ssubset (mem_filter.mp z.property).1))
        (Nat.cast_nonneg _)
    · split <;> norm_num

lemma elect_sum_le (G : SimpleGraph α) (S : Finset α) :
    ∑ x ∈ S, elect G S x ≤ 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases big : 1 < S.card
    · simp_rw [elect_step big,div_eq_mul_inv,←sum_mul]
      rw [sum_comm]
      have le : ∀ z ∈ leaves G S, ∑ x ∈ S, elect G (S.erase z) x ≤ 1 := by
        intro z hz
        have zs := (mem_filter.mp hz).1
        rw [←add_sum_erase _ _ zs,elect_out G (notMem_erase _ _),zero_add]
        exact ih _ (erase_ssubset zs)
      have u := sum_le_sum le
      rw [sum_const,nsmul_eq_mul,mul_one] at u
      by_cases zero : (leaves G S).card = 0
      · simp [zero]
      · rw [←div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
        exact u
    · by_cases e : S.card = 0
      · simp [card_eq_zero.mp e]
      obtain ⟨v,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
      simp [elect_sing]

def Chain (G : SimpleGraph α) (f : ℕ → α) :=
  Function.Injective f ∧ ∀ r s, G.Adj (f r) (f s) ↔ r+1=s ∨ s+1=r

def seg (f : ℕ → α) (m : ℕ) := (range (m+1)).image f
variable {f : ℕ → α}

lemma Chain.mem (c : Chain G f) (j m : ℕ) :
    f j ∈ seg f m ↔ j ≤ m := by simp [seg,c.1.eq_iff,mem_range]

lemma Chain.card (c : Chain G f) (m : ℕ) : (seg f m).card = m+1 := by
  rw [seg,card_image_of_injective _ c.1,card_range]

omit [DecidableEq α] in
lemma Chain.tail (c : Chain G f) : Chain G (fun j => f (j+1)) := by
  refine ⟨fun _ _ e => Nat.succ.inj (c.1 e),fun a b => ?_⟩
  rw [c.2]
  omega

lemma Chain.ends (c : Chain G f) (m : ℕ) :
    leaves G (seg f (m+1)) = {f 0, f (m+1)} := by
  ext x
  rw [leaves,mem_filter,mem_insert,mem_singleton]
  have adj (i : ℕ) (y : α) (h : y ∈ seg f (m+1) ∧ G.Adj (f i) y) :
      ∃ j, j ≤ m+1 ∧ (i+1=j ∨ j+1=i) ∧ y = f j := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h.1
    exact ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),(c.2 _ _).mp h.2,rfl⟩
  constructor
  · rintro ⟨hx,u,_,uniq⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have h := mem_range.mp hi
    by_cases z : i = 0
    · exact Or.inl (congrArg f z)
    by_cases e : i = m+1
    · exact Or.inr (congrArg f e)
    have lo := uniq (f (i-1)) ⟨(c.mem _ _).mpr (by omega),(c.2 _ _).mpr (by omega)⟩
    have up := uniq (f (i+1)) ⟨(c.mem _ _).mpr (by omega),(c.2 _ _).mpr (by omega)⟩
    have := c.1 (lo.trans up.symm)
    omega
  · rintro (rfl|rfl)
    · refine ⟨(c.mem _ _).mpr (by omega), f 1,
        ⟨(c.mem _ _).mpr (by omega),(c.2 _ _).mpr (by omega)⟩,?_⟩
      intro y hy
      obtain ⟨j,_,e,rfl⟩ := adj _ _ hy
      exact congrArg f (by omega)
    · refine ⟨(c.mem _ _).mpr le_rfl, f m,
        ⟨(c.mem _ _).mpr (by omega),(c.2 _ _).mpr (by omega)⟩,?_⟩
      intro y hy
      obtain ⟨j,hj,e,rfl⟩ := adj _ _ hy
      exact congrArg f (by omega)

lemma Chain.erase_right (c : Chain G f) (m : ℕ) :
    (seg f (m+1)).erase (f (m+1)) = seg f m := by
  rw [seg,range_add_one,image_insert]
  exact erase_insert ((c.mem (m+1) m).not.mpr (by omega))

lemma Chain.erase_left (c : Chain G f) (m : ℕ) :
    (seg f (m+1)).erase (f 0) = seg (fun j => f (j+1)) m := by
  ext x
  rw [mem_erase]
  constructor
  · rintro ⟨ne,h⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := mem_range.mp hj
    have : j ≠ 0 := fun e => ne (congrArg _ e)
    exact mem_image.mpr ⟨j-1,mem_range.mpr (by omega),congrArg f (by omega)⟩
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := mem_range.mp hj
    exact ⟨c.1.ne (by omega),(c.mem _ _).mpr (by omega)⟩

theorem Chain.law (c : Chain G f) (m r : ℕ) : elect G (seg f m) (f r) = coin m r := by
  induction m generalizing f r with
  | zero => simp [seg,elect_sing,c.1.eq_iff]
  | succ m ih =>
    have diff : f 0 ≠ f (m+1) := c.1.ne (by omega)
    rw [elect_step (by rw [c.card];omega), c.ends, sum_pair diff, card_pair diff,
      c.erase_left,c.erase_right]
    cases r with
    | zero =>
      have out : f 0 ∉ seg (fun j => f (j+1)) m := by
        intro h
        obtain ⟨j,_,e⟩ := mem_image.mp h
        have := c.1 e
        omega
      rw [elect_out G out,ih c 0]
      push_cast
      linarith [coin_zero m]
    | succ r =>
      rw [show elect G (seg (fun j => f (j+1)) m) (f (r+1)) = coin m r from ih c.tail r,ih c (r+1)]
      push_cast
      linarith [coin_succ m r]

theorem Chain.collision_eq (c : Chain G f) (m : ℕ) :
    collision G (seg f m) = central m := by
  unfold collision
  rw [show seg f m = (range (m+1)).image f from rfl]
  rw [sum_image c.1.injOn]
  change ∑ i ∈ range (m+1), (elect G (seg f m) (f i))^2 = _
  simp_rw [c.law]
  exact sum_squares m

end
end Spider
