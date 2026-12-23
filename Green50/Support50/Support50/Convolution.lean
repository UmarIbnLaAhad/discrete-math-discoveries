module
public import Support50.Moments
/-! Convolution, written directly as an explicit double sum.
Leading terms of disjoint index sets multiply without cancellation. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section

open Finset
namespace Support50

variable {n : ℕ} {S T : J n} {f g : Cube n}

def conv (f g : Cube n) : Cube n :=
  fun z => ∑ x, ∑ y, if z = x+y then f x*g y else 0

lemma conv_support {z : V n} (h : conv f g z ≠ 0) :
    ∃ x y, f x ≠ 0 ∧ g y ≠ 0 ∧ z = x+y := by
  by_contra! he
  apply h
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  by_cases a : f x = 0
  · simp [a]
  by_cases b : g y = 0
  · simp [b]
  rw [ite_eq_right (he x y a b)]

lemma raw_moment (f g : Cube n) (S : J n) :
    moment (conv f g) S = ∑ x, ∑ y, f x*g y * mon (x+y) S := by
  unfold moment conv
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun y _ => ?_)
  simp [ite_mul]

lemma conv_moment (f g : Cube n) (S : J n) :
    moment (conv f g) S = ∑ T ∈ S.powerset, moment f T * moment g (S \ T) := by
  rw [raw_moment]
  have e (x y : V n) : mon (x+y) S = ∑ T ∈ S.powerset, mon x T * mon y (S \ T) :=
    Finset.prod_add x y S
  simp_rw [e,mul_sum]
  calc
    _ = ∑ x, ∑ T ∈ S.powerset, ∑ y, f x*g y * (mon x T * mon y (S \ T)) := by
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl (fun T _ => ?_)
      simp only [moment,sum_mul,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

lemma wt_split {M R : J n} (h : R ∈ M.powerset) :
    wt M = wt R + wt (M \ R) := by
  have a := wt_union (disjoint_sdiff : Disjoint R (M \ R))
  rwa [union_sdiff_of_subset (mem_powerset.mp h)] at a

lemma nz {a b : F} : a*b≠0 ↔ a≠0 ∧ b≠0 :=
  (show ∀ x y : F, x*y≠0 ↔ x≠0 ∧ y≠0 by decide) a b

lemma Lead.conv (a : Lead f S) (b : Lead g T) (d : Disjoint S T) :
    Lead (conv f g) (S ∪ T) := by
  constructor
  · rw [conv_moment, sum_eq_single S]
    · have he : (S ∪ T) \ S = T := by
        ext j
        simp only [mem_sdiff,mem_union]
        have h : j ∈ S → j ∉ T := fun m => Finset.disjoint_left.mp d m
        grind
      rw [he]
      exact nz.mpr ⟨a.1,b.1⟩
    · intro P hp h
      by_contra hx
      obtain ⟨i,j⟩ := nz.mp hx
      have c := a.2 _ i
      have e := b.2 _ j
      have u := wt_union d
      have v := wt_split hp
      exact h (wt_inj (by omega))
    · exact fun h => (h (mem_powerset.mpr subset_union_left)).elim
  · intro M hm
    by_contra! hr
    apply hm
    rw [conv_moment]
    apply sum_eq_zero
    intro P hp
    by_contra hx
    obtain ⟨i,j⟩ := nz.mp hx
    have c := a.2 _ i
    have e := b.2 _ j
    have u := wt_union d
    have v := wt_split hp
    omega
