module
public import FBInfoChain
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
/-! Finite distributions and independently sampled, retained labels. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50

/-- A point law on a finite space. -/
structure Point (V : Type) [Fintype V] where
  p : V → ℝ
  law : Law p

/-- A finite family with possibly repeated values. Conditioning labels
are retained when a functional on the members is averaged. -/
structure Family (E : Type) where
  I : Type
  [fin : Fintype I]
  p : I → ℝ
  law : Law p
  val : I → E
attribute [instance] Family.fin

variable {E F D : Type}
namespace Family
def avg (P : Family E) (f : E → ℝ) : ℝ :=
  ∑ i, P.p i * f (P.val i)

def pure (a : E) : Family E :=
  ⟨Unit, fun _ => 1, by constructor <;> simp, fun _ => a⟩

def map (P : Family E) (g : E → F) : Family F :=
  ⟨P.I,P.p,P.law, g ∘ P.val⟩

def bind (P : Family E) (g : E → Family F) : Family F where
  I := Σ i : P.I, (g (P.val i)).I
  p := fun x => P.p x.1 * (g (P.val x.1)).p x.2
  law := by
    constructor
    · exact fun x => mul_nonneg (P.law.1 _) ((g _).law.1 _)
    · rw [Fintype.sum_sigma]
      simp only [← mul_sum,(g _).law.2,mul_one,P.law.2]
  val := fun x => (g (P.val x.1)).val x.2

@[simp] theorem avg_bind (P : Family E) (g : E → Family F) (f : F → ℝ) :
    (P.bind g).avg f = P.avg fun x => (g x).avg f := by
  change (∑ i : Σ a : P.I, (g (P.val a)).I,
    (P.p i.1 * (g (P.val i.1)).p i.2) * f ((g (P.val i.1)).val i.2)) = _
  rw [Fintype.sum_sigma]
  simp only [avg,mul_assoc,mul_sum]

@[simp] theorem avg_map (P : Family E) (g : E → F) (f : F → ℝ) :
    (P.map g).avg f = P.avg fun x => f (g x) := rfl

@[simp] theorem avg_pure (x : E) (f : E → ℝ) : (pure x).avg f = f x := by
  change (∑ _ : Unit, (1:ℝ) * f x) = f x
  simp

@[simp] theorem avg_const (P : Family E) (a : ℝ) : P.avg (fun _ => a) = a := by
  rw [avg,← sum_mul,P.law.2,one_mul]

theorem avg_add (P : Family E) (f g : E → ℝ) :
    P.avg (fun x => f x + g x) = P.avg f + P.avg g := by simp [avg,mul_add,sum_add_distrib]

theorem avg_sub (P : Family E) (f g : E → ℝ) :
    P.avg (fun x => f x - g x) = P.avg f - P.avg g := by simp [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (P : Family E) (c : ℝ) (f : E → ℝ) :
    P.avg (fun x => c * f x) = c * P.avg f := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem exchange (P : Family E) (Q : Family F) (f : E → F → ℝ) :
    (P.avg fun x => Q.avg (f x)) = (Q.avg fun y => P.avg fun x => f x y) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

def Forall (P : Family E) (r : E → Prop) : Prop :=
  ∀ i, 0 < P.p i → r (P.val i)

lemma on_bind {P : Family E} {g : E → Family F} {r : F → Prop}
    (h : P.Forall fun x => (g x).Forall r) : (P.bind g).Forall r := by
  intro x hx
  exact h x.1 (pos_of_mul_pos_left hx ((g _).law.1 _)) x.2
    (pos_of_mul_pos_right hx (P.law.1 _))

lemma on_map {P : Family E} {g : E → F} {r : F → Prop}
    (h : P.Forall fun x => r (g x)) : (P.map g).Forall r :=
  fun i hi => h i hi

lemma avg_le (P : Family E) {f g : E → ℝ} (h : P.Forall fun x => f x ≤ g x) :
    P.avg f ≤ P.avg g := by
  refine sum_le_sum fun i _ => ?_
  rcases (P.law.1 i).eq_or_lt with e | e
  · simp [← e]
  exact mul_le_mul_of_nonneg_left (h i e) e.le

lemma avg_congr (P : Family E) {f g : E → ℝ} (h : P.Forall fun x => f x = g x) :
    P.avg f = P.avg g := by
  exact le_antisymm (P.avg_le fun i hi => (h i hi).le) (P.avg_le fun i hi => (h i hi).ge)

end Family

abbrev LawFam (G : Type) [Fintype G] := Family (Point G)

variable {X Y : Type} [Fintype X] [Fintype Y]
namespace Point
def image [DecidableEq Y] (f : X → Y) (P : Point X) : Point Y :=
  ⟨push f P.p,P.law.pushforward _⟩

def label (P : Point X) (g : X → E) : Family E where
  I := X
  p := P.p
  law := P.law
  val := g

def pair (P : Point X) (Q : Point Y) : Point (X × Y) :=
  ⟨independent P.p Q.p, P.law.jointLaw (fun _ => Q.law)⟩

def ent (P : Point X) := H P.p

@[ext] theorem ext {P Q : Point X} (h : ∀ i, P.p i=Q.p i) : P=Q := by
  cases P
  cases Q
  congr 1
  exact funext h

@[simp] lemma avg_label (P : Point X) (g : X → E) (f : E → ℝ) :
    (P.label g).avg f = ∑ x, P.p x * f (g x) := rfl
end Point

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]
omit [Fintype G] [DecidableEq G] in
@[simp] lemma twice_zero (x : G) : x+x = 0 := by
  have h := congrArg (fun z : ZMod 2 => z • x) (show (1:ZMod 2)+1=0 by decide)
  simpa only [add_smul,one_smul,zero_smul] using h

omit [Fintype G] [DecidableEq G] in
@[simp] lemma flip_twice (t x : G) : t+(t+x) = x := by rw [← add_assoc,twice_zero,zero_add]

omit [Fintype G] [DecidableEq G] in
lemma minus_eq (t : G) : -t=t := neg_eq_of_add_eq_zero_right (twice_zero _)
