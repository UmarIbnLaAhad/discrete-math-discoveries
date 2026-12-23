module
public import Dense50.Powers
public import Dense50.Variation
/-! The barycenter of independently labelled convolution powers is the
convolution power of the original law. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family

def conv (p : Point G) : ℕ → Point G
  | 0 => p
  | j+1 => (conv p j).plus p

def Mean {E : Type} [Fintype E] (P : LawFam E) (p : Point E) :=
  ∀ x : E, (P.avg fun u => u.p x) = p.p x

lemma Family.avg_sum {A X : Type} [Fintype X] (P : Family A) (f : A → X → ℝ) :
    (P.avg fun a => ∑ x, f a x) = ∑ x, P.avg (fun a => f a x) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

lemma Family.avg_right {A : Type} (P : Family A) (c : ℝ) (f : A → ℝ) :
    (P.avg fun a => f a * c) = P.avg f * c := by
  simp only [avg,sum_mul,mul_assoc]

omit [DecidableEq G] in
theorem mean_cut (p : Point G) (T : Flat G) :
    Mean (cut (Family.pure p) T) p := by
  intro x
  simp only [cut,avg_bind,avg_pure,Point.fibers,Point.avg_label,Point.class_weight]
  simp

theorem mean_sum {P Q : LawFam G} {p q : Point G} (a : Mean P p) (b : Mean Q q) :
    Mean (addLaw P Q) (p.plus q) := by
  intro t
  unfold Mean at a b
  simp only [addLaw,avg_bind,avg_map,Point.plus_formula,avg_sum,avg_mul,b,avg_right,a]

theorem mean_fold (p : Point G) (T : Flat G) (j : ℕ) :
    Mean (foldLaw (cut (Family.pure p) T) j) (conv p j) := by
  induction j with
  | zero => exact mean_cut p T
  | succ j ih => exact mean_sum ih (mean_cut p T)

omit [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G] in
lemma Mean.test {P : LawFam G} {p : Point G} (a : Mean P p) (E : G → Bool) :
    (P.avg fun u => event u.p E) = event p.p E := by
  unfold Mean at a
  simp only [event_eq,avg_sum,avg_right,a]

/-- j+1 independent summands after forgetting the quotient labels. -/
theorem tv_est (p : Point G) (T : Flat G) (j : ℕ) {v : G} (hv : v ∈ T)
    (E : G → Bool) :
    (swing (conv p j) v E)^2 ≤ 4*h T (foldLaw (cut (Family.pure p) T) j) := by
  have a := event_fits (fits_fold (fits_cut (Family.pure p) T) j) hv E
  rw [show (fun r => swing r v E) = (fun r => event r.p (fun x => E (v+x)) - event r.p E)
    from rfl,avg_sub,(mean_fold p T j).test,(mean_fold p T j).test] at a
  exact a

#print axioms tv_est
end Dense50
