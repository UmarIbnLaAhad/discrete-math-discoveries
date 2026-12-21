import GraphTerms.Costs
import Mathlib.Data.Nat.Sqrt

noncomputable section
open Finset
open scoped Classical
namespace GraphTerms

/-- Integer supporting lines to the exponential at consecutive integer points. -/
def loss (a b : ℕ) : ℤ := 2^a - 2^b*((a:ℤ)+1-b)

lemma loss_spec (a b : ℕ) : 0 ≤ loss a b ∧ (loss a b = 0 ↔ a=b ∨ a=b+1) := by
  by_cases h : b ≤ a
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have eq : loss (b+d) b = (2:ℤ)^b * (2^d-((d:ℤ)+1)) := by
      unfold loss
      rw [pow_add]
      push_cast
      ring
    rw [eq]
    by_cases d2 : 2 ≤ d
    · have strict : (d:ℤ)+1 < 2^d := by
        clear h eq
        induction d,d2 using Nat.le_induction with
        | base => norm_num
        | succ d _ ih =>
          rw [pow_succ]
          push_cast
          linarith only [ih, Nat.cast_nonneg (α := ℤ) d]
      have p : 0 < (2:ℤ)^b*(2^d-((d:ℤ)+1)) := mul_pos (by positivity) (by omega)
      omega
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;> norm_num
  · have m := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ 2^b by positivity)
      (show (a:ℤ)+1-b ≤ 0 by omega)
    have p : (0:ℤ) < 2^a := by positivity
    unfold loss
    omega

def adjCost (k : ℕ) : ℤ := 2^(k-1)*((k:ℤ)-2)+k
def plane (n k t : ℕ) : ℤ := 2^(t-2)*((n:ℤ)+k*((k:ℤ)+1-t)) - adjCost k
def price (n k : ℕ) : ℤ := plane n k (k+n/k)
def optimum (n : ℕ) : ℤ := price n n.sqrt

def EvenLoad (C : VSet) (l : ℕ → ℕ) (q : ℕ) : Prop :=
  ∀ i ∈ C, l i+1=q ∨ l i=q

variable {C : VSet} {l : ℕ → ℕ} {n k t : ℕ}

lemma cost_sum (ne : C.Nonempty) (l : ℕ → ℕ) :
    (cost C l : ℤ) + adjCost C.card = ∑ i ∈ C, (2:ℤ)^((C.card-1)+l i) := by
  have u (i) : ((2^l i-1:ℕ):ℤ) = 2^l i-1 := by
    rw [Nat.cast_sub (Nat.pow_pos (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  have hp : (2:ℤ)^C.card = 2^(C.card-1)*2 := by exact_mod_cast pow_split (card_pos.mpr ne)
  rw [cost,adjCost,Nat.cast_add,Nat.cast_sub Nat.lt_two_pow_self.le,Nat.cast_mul,
    Nat.cast_sum]
  simp only [u,Nat.cast_pow,Nat.cast_ofNat,sum_sub_distrib,sum_const,nsmul_eq_mul,
    mul_one,pow_add,←mul_sum]
  rw [hp]
  ring

lemma tangent_gap (ne : C.Nonempty) (ord : C.card + ∑ i ∈ C, l i = n)
    (ht : 2 ≤ t) :
    (cost C l : ℤ) - plane n C.card t =
      ∑ i ∈ C, loss (C.card-1+l i) (t-2) := by
  have one := card_pos.mpr ne
  have e : (n:ℤ) = (C.card:ℤ)+∑ i ∈ C,(l i:ℤ) := by exact_mod_cast ord.symm
  simp only [loss, sum_sub_distrib, ← cost_sum ne l, ←mul_sum]
  simp only [Nat.cast_add,Nat.cast_sub (show 1 ≤ C.card from one),Nat.cast_sub ht,
    Nat.cast_one,Nat.cast_ofNat,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [plane,e]
  ring

lemma plane_le (ne : C.Nonempty) (ord : C.card + ∑ i ∈ C, l i = n)
    (ht : 2 ≤ t) : plane n C.card t ≤ cost C l :=
  sub_nonneg.mp (by rw [tangent_gap ne ord ht];exact sum_nonneg (fun _ _ => (loss_spec _ _).1))

lemma plane_eq_iff (ne : C.Nonempty) (ord : C.card + ∑ i ∈ C, l i = n)
    {q : ℕ} (hq : 1 ≤ q) :
    (cost C l : ℤ) = plane n C.card (C.card+q) ↔ EvenLoad C l q := by
  have := card_pos.mpr ne
  rw [←sub_eq_zero, tangent_gap ne ord (show 2 ≤ C.card+q by omega),
      sum_eq_zero_iff_of_nonneg (fun i _ => (loss_spec _ _).1)]
  unfold EvenLoad
  simp only [(loss_spec _ _).2]
  exact forall_congr' fun i => forall_congr' fun _ => by omega

lemma price_le (ne : C.Nonempty) (ord : C.card + ∑ i ∈ C, l i = n) :
    price n C.card ≤ cost C l := by
  have p := card_pos.mpr ne
  have h : 1 ≤ n/C.card := (Nat.le_div_iff_mul_le p).mpr (by omega)
  exact plane_le ne ord (by omega)

lemma price_eq_iff (ne : C.Nonempty) (ord : C.card + ∑ i ∈ C, l i = n) :
    (cost C l : ℤ) = price n C.card ↔ EvenLoad C l (n/C.card) := by
  have p := card_pos.mpr ne
  exact plane_eq_iff ne ord ((Nat.le_div_iff_mul_le p).mpr (by omega))

lemma attain_price (lo : 1 ≤ k) (kn : k ≤ n) :
    ∃ (C : VSet) (l : ℕ → ℕ), C.Nonempty ∧ C.card = k ∧
      C.card + ∑ i ∈ C, l i = n ∧ (cost C l:ℤ)=price n k := by
  let l := fun i => n/k - 1 + if i < n%k then 1 else 0
  have hq : 1 ≤ n/k := (Nat.le_div_iff_mul_le lo).mpr (by simpa)
  have rem : (range k).filter (fun i => i < n%k) = range (n%k) := by
    ext i
    have := Nat.mod_lt n lo
    simp only [mem_filter,mem_range]; omega
  have ne := (show (range k).Nonempty from ⟨0,mem_range.mpr lo⟩)
  have ord : (range k).card + ∑ i ∈ range k, l i = n := by
    unfold l
    rw [sum_add_distrib,←sum_filter,rem,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      card_range,card_range,Nat.mul_one,Nat.mul_sub,Nat.mul_one]
    have := Nat.div_add_mod n k
    have := Nat.mul_le_mul_left k hq
    omega
  refine ⟨range k,l,ne,card_range _,ord,?_⟩
  have e := price_eq_iff ne ord
  rw [card_range] at e
  apply e.mpr
  intro i _
  unfold l
  split <;> omega

lemma plane_price (lo : 1 ≤ k) (kn : k ≤ n) (ht : 2 ≤ t) : plane n k t ≤ price n k := by
  obtain ⟨C,l,ne,rfl,ord,e⟩ := attain_price lo kn
  rw [←e]
  exact plane_le ne ord ht

end GraphTerms
