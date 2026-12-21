import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Convert
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-!
OEIS A402716. All graphs are taken on a finite set of distinct natural labels.
The value of an idempotent variable on a subset is its membership indicator.
The signed transform below recovers the unique multilinear coefficients.
-/
noncomputable section
open Finset
open scoped Classical
namespace GraphTerms

abbrev VSet := Finset ℕ
abbrev Graph := SimpleGraph ℕ
abbrev Poly := VSet → ℤ

def alt (f : Poly) (T : VSet) : ℤ := ∑ A ∈ T.powerset, (-1:ℤ)^A.card * f A

@[simp] lemma alt_empty (f : Poly) : alt f ∅ = f ∅ := by simp [alt]

lemma alt_congr {f g : Poly} {T : VSet} (h : ∀ A ⊆ T, f A = g A) : alt f T = alt g T := by
  unfold alt
  exact sum_congr rfl fun A hA => by rw [h _ (mem_powerset.mp hA)]

lemma alt_insert (f : Poly) {v : ℕ} {T : VSet} (hv : v ∉ T) :
    alt f (insert v T) = alt f T - alt (fun A => f (insert v A)) T := by
  unfold alt
  rw [sum_powerset_insert hv, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun A hA => ?_
  rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hA) hv), pow_succ]
  ring

lemma alt_sub (f g : Poly) (T : VSet) :
    alt (fun A => f A - g A) T = alt f T - alt g T := by
  simp [alt,mul_sub,sum_sub_distrib]

lemma alt_alt (f : Poly) (T : VSet) : alt (alt f) T = f T := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp
  | @insert v T hv ih =>
    rw [alt_insert _ hv, ih]
    have eq : alt (fun A => alt f (insert v A)) T =
        alt (fun A => alt f A - alt (fun B => f (insert v B)) A) T :=
      alt_congr fun _ ha => alt_insert _ (notMem_mono ha hv)
    rw [eq, alt_sub, ih, ih, sub_sub_cancel]

/-- The coefficient of the squarefree monomial on T. -/
def coeff (f : Poly) (T : VSet) := (-1:ℤ)^T.card * alt f T

theorem expansion (f : Poly) (S : VSet) : ∑ T ∈ S.powerset, coeff f T = f S :=
  alt_alt f S

theorem unique_coeff (f a : Poly) (h : ∀ S, ∑ T ∈ S.powerset, a T = f S) :
    a = coeff f := by
  let b := fun T : VSet => (-1:ℤ)^T.card * a T
  have hb : alt b = f := by
    funext S
    rw [← h S]
    refine sum_congr rfl fun T _ => ?_
    dsimp only [b]
    rw [← mul_assoc, ← mul_pow]
    norm_num
  funext S
  rw [coeff, ← hb, alt_alt]
  dsimp only [b]
  rw [← mul_assoc, ← mul_pow]
  norm_num

lemma alt_delta {f : Poly} {T : VSet} (h : ∀ A ⊆ T, A ≠ ∅ → f A = 0) :
    alt f T = f ∅ := by
  unfold alt
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset T))]
  · simp
  · intro A hA ne
    rw [h A (mem_powerset.mp hA) ne, mul_zero]

lemma alt_union (f : Poly) {U W : VSet} (dis : Disjoint U W) :
    alt f (U ∪ W) = alt (fun B => alt (fun A => f (A ∪ B)) U) W := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp
  | @insert w W hw ih =>
    rw [disjoint_insert_right] at dis
    rw [union_insert, alt_insert _ (by simp [hw, dis.1]), alt_insert _ hw, ih _ dis.2,
        ih _ dis.2]
    simp only [union_insert]

/-- Specializing the variables in J to 1 cannot create a new monomial
unless one of the original monomials projected onto it. -/
lemma lift_term {f : Poly} {J T : VSet} (d : Disjoint T J)
    (ne : alt (fun A => f (A ∪ J)) T ≠ 0) :
    ∃ D ⊆ J, alt f (T ∪ D) ≠ 0 := by
  induction J using Finset.induction_on generalizing T with
  | empty => exact ⟨∅,by simp,by simpa using ne⟩
  | @insert v J hv ih =>
    rw [disjoint_insert_right] at d
    by_cases hx : alt (fun A => f (A ∪ J)) T = 0
    · have ht : alt (fun A => f (A ∪ J)) (insert v T) ≠ 0 := by
        rw [alt_insert _ d.1, hx]
        simpa only [insert_union, union_insert, zero_sub, neg_ne_zero] using ne
      obtain ⟨D,hD,h⟩ := ih (by simp [disjoint_insert_left, hv,d.2]) ht
      exact ⟨insert v D, insert_subset_insert v hD, by simpa only [insert_union,union_insert] using h⟩
    · obtain ⟨D,hD,h⟩ := ih d.2 hx
      exact ⟨D,hD.trans (subset_insert v J),h⟩

lemma powers_union {M : Type} [AddCommMonoid M] (f : VSet → M)
    {U W : VSet} (dis : Disjoint U W) :
    ∑ T ∈ (U ∪ W).powerset, f T = ∑ A ∈ U.powerset, ∑ B ∈ W.powerset, f (A ∪ B) := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp
  | @insert v U hv ih =>
    rw [disjoint_insert_left] at dis
    rw [insert_union, sum_powerset_insert (by simp [hv, dis.1]), sum_powerset_insert hv,
      ih _ dis.2, ih _ dis.2]
    simp only [insert_union]

def Ind (G : Graph) (S : VSet) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ¬ G.Adj x y

lemma Ind.sub {G : Graph} {T S : VSet} (h : Ind G S) (t : T ⊆ S) : Ind G T :=
  fun _ hx _ hy => h (t hx) (t hy)

@[simp] lemma ind_empty (G : Graph) : Ind G ∅ := by simp [Ind]
@[simp] lemma ind_one (G : Graph) (v : ℕ) : Ind G {v} := by simp [Ind]

def val (G : Graph) (S : VSet) : ℤ := if Ind G S then 1 else 0

/-- Product over unordered edges, written with the smaller endpoint first. -/
def edgeProduct (G : Graph) (V : VSet) (S : VSet) : ℤ :=
  ∏ i ∈ V, ∏ j ∈ V with i < j ∧ G.Adj i j,
    (1 - (if i ∈ S then (1:ℤ) else 0) * (if j ∈ S then (1:ℤ) else 0))

theorem product_eq {G : Graph} {V S : VSet} (h : S ⊆ V) :
    edgeProduct G V S = val G S := by
  unfold edgeProduct val
  split
  · rename_i ind
    refine prod_eq_one fun i _ => prod_eq_one fun j hj => ?_
    have hn := (mem_filter.mp hj).2.2
    split_ifs with hi hj' <;> try norm_num
    exact (ind hi hj' hn).elim
  · rename_i notind
    unfold Ind at notind
    push Not at notind
    obtain ⟨x,hx,y,hy,adj⟩ := notind
    have zero (u v : ℕ) (hu : u ∈ S) (hv : v ∈ S) (uv : u < v) (a : G.Adj u v) :
        (∏ i ∈ V, ∏ j ∈ V with i < j ∧ G.Adj i j,
          (1 - (if i ∈ S then (1:ℤ) else 0) * (if j ∈ S then (1:ℤ) else 0))) = 0 := by
      apply prod_eq_zero (h hu)
      apply prod_eq_zero (mem_filter.mpr ⟨h hv,uv,a⟩)
      simp [hu,hv]
    rcases lt_or_gt_of_ne adj.ne with l|l
    · exact zero x y hx hy l adj
    · exact zero y x hy hx l adj.symm

def F (G : Graph) (V : VSet) : ℕ :=
  (V.powerset.filter (fun T => alt (val G) T ≠ 0)).card

/-- The exact quantity minimized in the OEIS question. -/
def terms (G : Graph) (V : VSet) : ℕ :=
  (V.powerset.filter fun T => coeff (fun S => 1 - edgeProduct G V S) T ≠ 0).card

theorem terms_add_one (G : Graph) (V : VSet) : terms G V + 1 = F G V := by
  let L := V.powerset.filter fun T => coeff (fun S => 1 - edgeProduct G V S) T ≠ 0
  have h0 : ∅ ∉ L := by
    simp [L,coeff,edgeProduct]
  have h : V.powerset.filter (fun T => alt (val G) T ≠ 0) = insert ∅ L := by
    ext T
    by_cases he : T = ∅
    · subst T
      simp [val]
    rw [mem_insert, or_iff_right he]
    unfold L
    rw [mem_filter,mem_filter,mem_powerset]
    refine and_congr_right fun ht => ?_
    unfold coeff
    have c1 : alt (fun _ => 1) T = 0 := by
      have eq := prod_one_add (f := fun _ : ℕ => (-1:ℤ)) T
      simpa [alt, he, prod_const, card_pos.mpr (nonempty_iff_ne_empty.mpr he),
        zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he))] using eq.symm
    rw [alt_sub, c1, zero_sub,
      alt_congr (f := edgeProduct G V) (g := val G) (T := T)
        (fun _ ha => product_eq (ha.trans ht))]
    simp
  exact (show L.card + 1 = _ by rw [F,h,card_insert_of_notMem h0])

end GraphTerms
