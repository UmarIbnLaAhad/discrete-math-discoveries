import Spider.Binomial
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Spider
open Finset
open scoped Classical
noncomputable section

abbrev State (k : ℕ) := Fin k → ℕ
variable {k : ℕ}

def active (a : State k) := univ.filter (fun j => 0 < a j)
def mass (a : State k) := ∑ i, a i
def put (a : State k) (i : Fin k) (n : ℕ) : State k :=
  fun j => if j = i then n else a j
def cut (a : State k) (i : Fin k) := put a i (a i - 1)
def full (k L : ℕ) : State k := fun _ => L

@[simp] lemma mem_active {a : State k} {i : Fin k} : i ∈ active a ↔ 0 < a i := by
  simp [active]
@[simp] lemma put_same (a : State k) (i : Fin k) (n : ℕ) : put a i n i = n := by simp [put]
@[simp] lemma put_back (a : State k) (i : Fin k) : put a i (a i) = a := by
  funext j
  by_cases h : j = i <;> simp [put,h]
@[simp] lemma cut_same (a : State k) (i : Fin k) : cut a i i = a i-1 := by simp [cut]
lemma cut_other (a : State k) {i j : Fin k} (ne : j ≠ i) : cut a i j = a j := by
  simp [cut,put,ne]
lemma cut_inactive {a : State k} {i : Fin k} (h : i ∉ active a) : cut a i = a := by
  have : a i = 0 := by simp at h;omega
  rw [cut,show a i-1=a i by omega,put_back]
lemma mass_cut {a : State k} {i : Fin k} (hi : i ∈ active a) :
    mass (cut a i) + 1 = mass a := by
  have e : ∑ j ∈ univ.erase i, cut a i j = ∑ j ∈ univ.erase i, a j :=
    sum_congr rfl fun j h => cut_other _ (mem_erase.mp h).1
  unfold mass
  rw [← sum_erase_add _ _ (mem_univ i),←sum_erase_add _ a (mem_univ i),e,cut_same]
  have := mem_active.mp hi
  omega

lemma mass_pos {a : State k} : 0 < mass a ↔ (active a).Nonempty := by
  constructor
  · intro pos
    by_contra bad
    have z (i) : a i = 0 := by
      by_contra! ne
      exact bad ⟨i,mem_active.mpr (by omega)⟩
    simp [mass,z] at pos
  · rintro ⟨i,h⟩
    exact lt_of_lt_of_le (mem_active.mp h)
      (single_le_sum (s := univ) (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i))

lemma active_le_mass (a : State k) : (active a).card ≤ mass a := by
  have e : ∑ _ ∈ active a, (1:ℕ) ≤ ∑ i ∈ active a, a i :=
    sum_le_sum fun _ h => mem_active.mp h
  simpa [mass] using e.trans (sum_le_sum_of_subset (subset_univ _))

/-- Expected payoff on a specified arm when only one arm remains. -/
def race (a : State k) (i : Fin k) (g : ℕ → ℚ) : ℚ :=
  if 1 < (active a).card then
    (∑ j ∈ (active a).attach, race (cut a j.val) i g) / (active a).card
  else g (a i)
termination_by mass a
decreasing_by
  have := mass_cut j.property
  omega

variable {a : State k} {i : Fin k} {g : ℕ → ℚ}

lemma race_stop (h : (active a).card ≤ 1) (i : Fin k) (g : ℕ → ℚ) :
    race a i g = g (a i) := by
  rw [race,ite_eq_right (not_lt.mpr h)]

lemma race_step (h : 1 < (active a).card) (i : Fin k) (g : ℕ → ℚ) :
    race a i g = (∑ j ∈ active a, race (cut a j) i g) / (active a).card := by
  rw [race,ite_eq_left h, sum_attach (active a) (fun j => race (cut a j) i g)]

lemma race_mul (h : 1 < (active a).card) (i : Fin k) (g : ℕ → ℚ) :
    ((active a).card:ℚ)*race a i g = ∑ j ∈ active a, race (cut a j) i g := by
  have p : 0 < ((active a).card:ℚ) := by exact_mod_cast (show 0 < (active a).card by omega)
  rw [race_step h]
  field_simp

/-- Choosing a uniformly random label and ignoring empty labels gives
the same equation, with explicit self-loops. -/
lemma race_all (h : 1 < (active a).card) (i : Fin k) (g : ℕ → ℚ) :
    (k:ℚ)*race a i g = ∑ j, race (cut a j) i g := by
  have eq := sum_subset (f := fun j => race (cut a j) i g - race a i g)
    (subset_univ (active a)) (fun j _ hj => by rw [cut_inactive hj,sub_self])
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,nsmul_eq_mul,←race_mul h] at eq
  linarith

lemma state_induction {P : State k → Prop}
    (base : ∀ a, (active a).card ≤ 1 → P a)
    (step : ∀ a, 1 < (active a).card → (∀ j ∈ active a, P (cut a j)) → P a)
    (a : State k) : P a := by
  induction a using (measure mass).wf.induction with
  | h a ih =>
    rcases le_or_gt (active a).card 1 with s|b
    · exact base a s
    · exact step a b (fun j hj => ih _ (show mass (cut a j) < mass a by
        have := mass_cut hj;omega))

lemma race_le_one (hg : ∀ m, g m ≤ 1) (a : State k) (i : Fin k) : race a i g ≤ 1 := by
  induction a using state_induction with
  | base a h => rw [race_stop h]; exact hg _
  | step a h ih =>
    apply le_of_mul_le_mul_left _
      (show 0 < ((active a).card:ℚ) by exact_mod_cast (show 0 < (active a).card by omega))
    rw [race_mul h]
    simpa using sum_le_sum ih

lemma race_zero (hg : g 0 = 0) (hi : a i = 0) : race a i g = 0 := by
  induction a using state_induction with
  | base a h => rw [race_stop h,hi,hg]
  | step a h ih =>
    rw [race_step h, sum_eq_zero, zero_div]
    intro j hj
    apply ih _ hj
    by_cases ne : i = j
    · subst j; simp [hi]
    · rw [cut_other a ne,hi]

lemma race_linear (a : State k) (i : Fin k) (f g : ℕ → ℚ) (c : ℚ) :
    race a i (fun m => f m - c*g m) = race a i f - c*race a i g := by
  induction a using state_induction with
  | base a h => rw [race_stop h,race_stop h,race_stop h]
  | step a h ih =>
    rw [race_step h,race_step h _ f,race_step h _ g,sum_congr rfl ih,
      sum_sub_distrib,← mul_sum]
    ring

end
end Spider
