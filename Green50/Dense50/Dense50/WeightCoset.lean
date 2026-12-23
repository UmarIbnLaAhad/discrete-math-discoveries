module
public import Dense50.Padding
import Mathlib.FieldTheory.Finiteness
/-! The mean weight on an arbitrary affine coset is controlled by
the rank of the free coordinate functions. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50.Lower
variable {I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] [DecidableEq D]

variable {d b n : ℕ}
abbrev Coord (d b : ℕ) := Fin d × Fin b

def live (T : Flat (Ambient d b n)) : Finset (Coord d b) :=
  univ.filter fun i => ∃ x : T, x.val.1 i.1 i.2 ≠ 0

def bit (c : F) : ℝ := if c=0 then 0 else 1

lemma bit_flip (c e : F) (h : e ≠ 0) : bit (c+e) + bit c = 1 := by
  have t : ∀ x : F, x=0 ∨ x=1 := by decide
  rcases t e with rfl|rfl
  · contradiction
  rcases t c with rfl|rfl
  · simp [bit]
  · rw [twice_zero]
    simp [bit]

lemma row_sum (x : Rows d b) :
    weightAll x = ∑ i : Coord d b, bit (x i.1 i.2) := by
  rw [weightAll,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  change (wt (x i) : ℝ) = ∑ j, bit (x i j)
  rw [wt,←sum_boole]
  simp [bit,ite_not]

lemma live_big (T : Flat (Ambient d b n)) :
    d*b ≤ codim T + (live T).card := by
  let f : T → Cube (live T) × Row n := fun x =>
    (fun i => x.val.1 i.val.1 i.val.2,x.val.2)
  have hi : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    apply Prod.ext
    · funext i j
      by_cases h : (i,j) ∈ live T
      · exact congrArg (fun z => z.1 ⟨(i,j),h⟩) e
      have t (u : T) : u.val.1 i j = 0 := by
        by_contra z
        exact h (mem_filter.mpr ⟨mem_univ _,u,z⟩)
      rw [t,t]
    exact congrArg (fun z : Cube (live T) × Row n => z.2) e
  have y := Fintype.card_le_of_injective f hi
  have c : Fintype.card (Cube (live T)) = 2^(live T).card := by
    simp [Cube,F,ZMod.card]
  rw [Fintype.card_prod,c,size_row] at y
  have a : Fintype.card (Ambient d b n) = 2^(codim T) * Fintype.card T := by
    have w := Submodule.card_eq_card_quotient_mul_card T
    simp only [Nat.card_eq_fintype_card] at w
    refine w.trans ?_
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Ambient d b n ⧸ T),ZMod.card]
    exact mul_comm _ _
  rw [Fintype.card_prod,size_rows,size_row] at a
  have g := a.le.trans (Nat.mul_le_mul_left (2^codim T) y)
  rw [←pow_add,←pow_add,←pow_add] at g
  have j := (pow_le_pow_iff_right₀ (show 1 < (2:ℕ) by decide)).mp g
  omega

lemma bit_mean (T : Flat (Ambient d b n)) (v : Ambient d b n)
    (i : Coord d b) (hi : i ∈ live T) :
    expect (uni T) (fun x => bit ((v+x.val).1 i.1 i.2)) = 1/2 := by
  obtain ⟨u,hu⟩ := (mem_filter.mp hi).2
  let f (x : T) := bit ((v+x.val).1 i.1 i.2)
  have e (x : T) : f (u+x)+f x = 1 := by
    rw [add_comm u x]
    simp only [f,Submodule.coe_add,Prod.fst_add,Pi.add_apply,←add_assoc]
    exact bit_flip _ _ hu
  have a : expect (uni T) (fun x => f (u+x)) = expect (uni T) f :=
    Point.sum_flip (fun x : T => (uni T).p x * f x) u
  have b : expect (uni T) (fun x => f (u+x)+f x) = 1 := by
    simp only [e,expect_one]
  unfold expect at b
  simp only [mul_add,sum_add_distrib] at b
  change expect (uni T) (fun x => f (u+x)) + expect (uni T) f = 1 at b
  change expect (uni T) f = _
  linarith only [a,b]

lemma avg_weight (T : Flat (Ambient d b n)) (v : Ambient d b n)
    (small : (codim T:ℝ) ≤ (d:ℝ)*b /32) :
    31/64 * ((d:ℝ)*b) ≤ expect (uni T) (fun x => weightAll ((v+x.val).1)) := by
  have all : ((d*b:ℕ):ℝ) ≤ (codim T:ℝ)+(live T).card := by exact_mod_cast live_big T
  push_cast at all
  simp only [row_sum,expect_sum]
  let f (i : Coord d b) := expect (uni T) (fun x => bit ((v+x.val).1 i.1 i.2))
  have e : (∑ i ∈ live T, (1:ℝ)/2) = ∑ i ∈ live T, f i :=
    sum_congr rfl fun i hi => (bit_mean T v i hi).symm
  rw [sum_const,nsmul_eq_mul] at e
  have h : (∑ i ∈ live T,f i) ≤ ∑ i,f i := by
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_
    intro i _ _
    exact sum_nonneg fun x _ => mul_nonneg ((uni T).law.1 x)
      (ite_nonneg le_rfl zero_le_one)
  change _ ≤ ∑ i,f i
  linarith only [h,e,all,small]

#print axioms avg_weight
end Dense50.Lower
