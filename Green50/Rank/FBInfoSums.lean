module

public import FBInfoDouble
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open Finset Real
namespace Sharp.FB

/-- A probability law with a finite, injectively labelled alphabet. The
abelian group containing the alphabet need not be finite. -/
structure FinLaw (G : Type) where
  alphabet : Type
  [fin : Fintype alphabet]
  [dec : DecidableEq alphabet]
  val : alphabet → G
  inj : Function.Injective val
  mass : alphabet → ℝ
  law : Law mass

attribute [instance] FinLaw.fin FinLaw.dec

namespace FinLaw
variable {G : Type} [AddCommGroup G] [DecidableEq G]

def entropy (x : FinLaw G) : ℝ := H x.mass
def av (x : FinLaw G) (f : G → ℝ) : ℝ := ∑ i, x.mass i * f (x.val i)
def atPoint (x : FinLaw G) (g : G) : ℝ := x.av fun z => if z=g then 1 else 0

omit [AddCommGroup G] in
lemma atPoint_val (x : FinLaw G) (i : x.alphabet) : x.atPoint (x.val i) = x.mass i := by
  simp [atPoint,av,x.inj.eq_iff,mul_ite]

omit [AddCommGroup G] in
theorem entropy_av (x : FinLaw G) :
    x.entropy = x.av (fun z => -log (x.atPoint z)) := by
  simp only [entropy, av, atPoint_val, H_log]

omit [AddCommGroup G] in
theorem entropy_eq (x y : FinLaw G) (h : ∀ f, x.av f = y.av f) :
    x.entropy = y.entropy := by
  have e : x.atPoint = y.atPoint := funext fun g => h _
  rw [entropy_av,entropy_av,e,h]

def sums (x y : FinLaw G) : Finset G :=
  (univ : Finset (x.alphabet × y.alphabet)).image (fun a => x.val a.1 + y.val a.2)

def table (x y : FinLaw G) (a : x.alphabet × y.alphabet) : ↥(x.sums y) :=
  ⟨x.val a.1 + y.val a.2,mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩

lemma table_sur (x y : FinLaw G) : Function.Surjective (x.table y) := by
  rintro ⟨z,hz⟩
  obtain ⟨a,_,rfl⟩ := mem_image.mp hz
  exact ⟨a,rfl⟩

lemma table_left (x y : FinLaw G) (i : x.alphabet) :
    Function.Injective fun j => x.table y (i,j) := by
  intro j j' h
  exact y.inj (add_left_cancel (congrArg Subtype.val h))

lemma table_right (x y : FinLaw G) (j : y.alphabet) :
    Function.Injective fun i => x.table y (i,j) := by
  intro i i' h
  exact x.inj (add_right_cancel (congrArg Subtype.val h))

/-- Sum of two independent laws, merging equal group elements. -/
def plus (x y : FinLaw G) : FinLaw G where
  alphabet := ↥(x.sums y)
  val := Subtype.val
  inj := Subtype.val_injective
  mass := push (x.table y) (independent x.mass y.mass)
  law := (independent_couples x.law y.law).law.pushforward _

def delta (x y : FinLaw G) : ℝ := D (x.table y) x.mass y.mass

lemma delta_nonneg (x y : FinLaw G) : 0 ≤ x.delta y :=
  D_nonneg x.law y.law (x.table y) (x.table_left y) (x.table_right y)

lemma le_plus (x y : FinLaw G) : y.entropy ≤ (x.plus y).entropy :=
  H_independent_ge x.law y.law (x.table y) (x.table_left y)

lemma av_plus (x y : FinLaw G) (f : G → ℝ) :
    (x.plus y).av f = x.av (fun z => y.av (fun u => f (z+u))) := by
  have hp := pushed_expectation (x.table y) (independent x.mass y.mass) (fun z => f z.val)
  rw [Fintype.sum_prod_type] at hp
  apply hp.trans
  simp only [av, independent, table, mul_sum,mul_assoc]

lemma entropy_comm (x y : FinLaw G) : (x.plus y).entropy = (y.plus x).entropy := by
  apply entropy_eq
  intro f
  rw [av_plus,av_plus]
  simp only [av,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [add_comm, mul_left_comm]

/-- The value at 0 is a padding value. Theorems use positive indices only. -/
def copies (x : FinLaw G) : ℕ → FinLaw G
  | 0 => x
  | 1 => x
  | n+2 => x.plus (x.copies (n+1))

lemma copies_step (x : FinLaw G) {n : ℕ} (hn : 1 ≤ n) :
    x.copies (n+1) = x.plus (x.copies n) := by
  cases n with
  | zero => exact (Nat.not_succ_le_zero _ hn).elim
  | succ n => rfl

lemma av_copies_sum (x : FinLaw G) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (f : G → ℝ) :
    (x.copies (n+m)).av f = ((x.copies n).plus (x.copies m)).av f := by
  induction n, hn using Nat.le_induction generalizing f with
  | base =>
    rw [Nat.add_comm, copies_step x hm]
    rfl
  | succ n hn ih =>
    rw [Nat.succ_add, copies_step x (hn.trans (Nat.le_add_right _ _)), copies_step x hn, av_plus]
    simp_rw [ih]
    rw [av_plus (x.plus _)]
    simp_rw [av_plus,add_assoc]

lemma entropy_double (x : FinLaw G) {n : ℕ} (hn : 1 ≤ n) :
    (x.copies (2*n)).entropy = ((x.copies n).plus (x.copies n)).entropy := by
  rw [two_mul]
  exact entropy_eq _ _ (x.av_copies_sum hn hn)

/-- Submodularity for an additive alphabet, with independent summands. -/
theorem entropic_doubling (x y : FinLaw G) :
    (x.plus x).entropy ≤ 2 * (x.plus y).entropy - y.entropy := by
  let target := (x.plus y).sums x
  have mem (a : ↥(x.sums x) × y.alphabet) : a.1.val + y.val a.2 ∈ target := by
    rcases a with ⟨z,j⟩
    obtain ⟨⟨i,t⟩,rfl⟩ := x.table_sur x z
    exact mem_image.mpr ⟨(x.table y (i,j),t),mem_univ _,add_right_comm _ _ _⟩
  let k : ↥(x.sums x) × y.alphabet → target := fun a => ⟨_,mem a⟩
  apply convolution_doubling x.law y.law (x.table y) ((x.plus y).table x)
    (x.table x) k (x.table_left y)
  · intro j i i' he
    have h : i.val + y.val j = i'.val + y.val j := congrArg Subtype.val he
    exact Subtype.ext (add_right_cancel h)
  · intro i j t
    apply Subtype.ext
    exact add_right_comm _ _ _
  · intro i t
    apply Subtype.ext
    exact add_comm _ _

theorem entropy_double_combined (x y : FinLaw G) :
    (x.plus x).entropy + (y.plus y).entropy ≤ x.entropy + y.entropy + 4 * x.delta y := by
  have h₁ := entropic_doubling x y
  have h₂ := entropic_doubling y x
  rw [entropy_comm y x] at h₂
  have h₃ : (x.plus y).entropy ≤ maxH (x.table y) x.mass y.mass :=
    (independent_couples x.law y.law).le_maxH (x.table y)
  unfold delta D
  change _ ≤ H x.mass + H y.mass + _
  unfold entropy at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

/-- The finite table identity used in the growth step holds for every
quadruple of finite laws on one abelian group. -/
theorem add_step (x y s t : FinLaw G) {θ : ℝ}
    (h : Minimizer (x.table y) x.mass y.mass θ) :
    (x.plus s).delta (y.plus t) ≤ s.delta t + θ *
      ((x.plus s).entropy + (y.plus t).entropy - s.entropy - t.entropy) := by
  apply growth_step h s.law t.law (s.table t) (x.table s) (y.table t)
    ((x.plus s).table (y.plus t)) (x.table_left s) (y.table_left t)
  intro i j u v i' j' u' v' h₁ h₂
  have hxy : x.val i + y.val j = x.val i' + y.val j' := congrArg Subtype.val h₁
  have hst : s.val u + t.val v = s.val u' + t.val v' := congrArg Subtype.val h₂
  apply Subtype.ext
  change x.val i + s.val u + (y.val j + t.val v) =
    x.val i' + s.val u' + (y.val j' + t.val v')
  rw [add_add_add_comm,hxy,hst,add_add_add_comm (x.val i') (s.val u') (y.val j')]

def F (x y : FinLaw G) (n : ℕ) : ℝ :=
  (x.copies n).entropy + (y.copies n).entropy - x.entropy - y.entropy

def Dn (x y : FinLaw G) (n : ℕ) : ℝ := (x.copies n).delta (y.copies n)

lemma F_one (x y : FinLaw G) : x.F y 1 = 0 := by
  simp only [F,copies]
  ring

lemma F_mono (x y : FinLaw G) {m n : ℕ} (hm : 1 ≤ m) (hle : m ≤ n) :
    x.F y m ≤ x.F y n := by
  induction n, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    apply ih.trans
    unfold F
    rw [copies_step x (hm.trans hn),copies_step y (hm.trans hn)]
    exact sub_le_sub (sub_le_sub (add_le_add (x.le_plus _) (y.le_plus _)) le_rfl) le_rfl

theorem step_total (x y : FinLaw G) {θ : ℝ} (h : Minimizer (x.table y) x.mass y.mass θ)
    {n : ℕ} (hn : 1 ≤ n) : x.Dn y n ≤ x.delta y + θ * x.F y n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [F_one,mul_zero,add_zero]
    exact le_rfl
  | succ n hn ih =>
    unfold Dn F at ih ⊢
    rw [copies_step x hn,copies_step y hn]
    linarith only [ih,add_step x y (x.copies n) (y.copies n) h]

theorem F_double (x y : FinLaw G) {n : ℕ} (hn : 1 ≤ n) :
    x.F y (2*n) ≤ x.F y n + 4*x.Dn y n := by
  unfold F Dn
  rw [entropy_double x hn,entropy_double y hn]
  linarith only [entropy_double_combined (x.copies n) (y.copies n)]

end FinLaw
end Sharp.FB

#print axioms Sharp.FB.FinLaw.step_total
#print axioms Sharp.FB.FinLaw.F_double

