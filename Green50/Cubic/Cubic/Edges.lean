module
public import Quad.RankStepCartan
public import Quad.ExtBasic

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Finset Quad Quad.Ext Quad.Ext.RankStep

namespace Cubic

/-- One nonzero squarefree monomial of degree three, in increasing order. -/
structure Edge (J : Type) [LinearOrder J] where
  a : J
  b : J
  c : J
  ab : a < b
  bc : b < c

variable {J : Type} [LinearOrder J]

def atom (e : Edge J) (z : E J F) := up e.a (up e.b (up e.c z))

def pairMatrix (a b : J) : J → J → F :=
  Pi.single a (Pi.single b 1) + Pi.single b (Pi.single a 1)

def link (e : Edge J) (i : J) : J → J → F :=
  (if i = e.a then pairMatrix e.b e.c else 0) +
  (if i = e.b then pairMatrix e.a e.c else 0) +
  (if i = e.c then pairMatrix e.a e.b else 0)

def polar : List (Edge J) → T3 J J
  | [] => 0
  | e :: es => link e + polar es

theorem alt_pair (a b : J) :
    (∀ j, pairMatrix a b j j = 0) ∧ ∀ j k, pairMatrix a b j k = pairMatrix a b k j := by
  have eq (j k : J) : pairMatrix a b j k =
      (if j=a ∧ k=b then 1 else 0) + (if j=b ∧ k=a then 1 else 0) := by
    by_cases ha : j=a <;> by_cases hb : j=b <;>
      simp only [pairMatrix,Pi.add_apply,Pi.single_apply,ha,hb,ite_true,ite_false,
        true_and,false_and,Pi.zero_apply] <;> split_ifs <;> simp_all
  constructor
  · intro j
    simp only [eq, and_comm, twice]
  · intro j k
    simp only [eq,and_comm,add_comm]

theorem alt_link (e : Edge J) : AltArray (link e) := by
  constructor
  · intro i j
    simp only [link, Pi.add_apply]
    split_ifs <;> simp [(alt_pair _ _).1]
  · intro i j k
    simp only [link, Pi.add_apply]
    split_ifs <;> simp only [(alt_pair _ _).2 j k, Pi.zero_apply]

theorem alt_polar (es : List (Edge J)) : AltArray (polar es) := by
  induction es with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  | cons e es ih =>
    obtain ⟨h1,h2⟩ := alt_link e
    constructor
    · intro i j
      simp [polar,h1,ih.1]
    · intro i j k
      simp only [polar,Pi.add_apply,h2 i j k,ih.2 i j k]

theorem atom_add (e : Edge J) (z w : E J F) :
    atom e (z+w) = atom e z + atom e w := by
  rw [atom,up_add,up_add,up_add]
  rfl

theorem atom_zero (e : Edge J) : atom e 0 = 0 := by
  simp [atom,up_zero]

theorem atom_small (e : Edge J) {k : ℕ} {z : E J F} (h : small k z) :
    small (k+3) (atom e z) := up_small _ (up_small _ (up_small _ h))

variable [Fintype J]

private theorem step_single (a b : J) (z : E J F) :
    step (Pi.single a (Pi.single b (1 : F))) z =
      if a < b then up a (up b z) else 0 := by
  unfold step
  rw [sum_eq_single a]
  · rw [sum_eq_single b]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

theorem step_pair {a b : J} (h : a < b) (z : E J F) :
    step (pairMatrix a b) z = up a (up b z) := by
  rw [pairMatrix,step_add_matrix,step_single,step_single,ite_eq_left h,ite_eq_right (not_lt.mpr h.le),add_zero]

theorem step_link (e : Edge J) (i : J) (z : E J F) :
    step (link e i) z =
      (if i=e.a then up e.b (up e.c z) else 0) +
      (if i=e.b then up e.a (up e.c z) else 0) +
      (if i=e.c then up e.a (up e.b z) else 0) := by
  rw [link,step_add_matrix,step_add_matrix]
  have h0 : step (0 : J → J → F) z = 0 := by simp [step]
  split_ifs <;> simp only [step_pair e.bc, step_pair e.ab,
    step_pair (lt_trans e.ab e.bc), h0]

theorem step_atom (M : J → J → F) (e : Edge J) (z : E J F) :
    step M (atom e z) = atom e (step M z) := by
  simp only [atom,up_step]

theorem link_atom (e : Edge J) (i : J) (z : E J F) :
    step (link e i) (atom e z) = 0 := by
  rw [step_atom, step_link]
  have e₁ : atom e (up e.b (up e.c z)) = 0 := by
    simp only [atom, up_comm e.c e.b, up_sq, up_zero]
  have e₂ : atom e (up e.a (up e.c z)) = 0 := by
    simp only [atom, up_comm e.c e.a, up_sq, up_zero]
  have e₃ : atom e (up e.a (up e.b z)) = 0 := by
    simp only [atom, up_comm e.c e.a, up_comm e.b e.a, up_sq]
  split_ifs <;> simp only [atom_add, e₁, e₂, e₃, atom_zero, add_zero]

def dir (i : J) : J → F := fun j => if i=j then 1 else 0

/-- Differentiating the exterior multiplication operator of one monomial. -/
theorem cartan_atom (e : Edge J) (i : J) (z : E J F) :
    contract (dir i) (atom e z) + atom e (contract (dir i) z) = step (link e i) z := by
  let v := dir i
  have h₁ := contract_up v e.a (up e.b (up e.c z))
  have h₂ := congrArg (raise e.a) (contract_up v e.b (up e.c z))
  have h₃ := congrArg (raise e.a) (congrArg (raise e.b) (contract_up v e.c z))
  simp only [map_add,map_smul] at h₂ h₃
  change up e.a (contract v (up e.b (up e.c z))) +
    up e.a (up e.b (contract v (up e.c z))) = v e.b • up e.a (up e.c z) at h₂
  change up e.a (up e.b (contract v (up e.c z))) +
    atom e (contract v z) = v e.c • up e.a (up e.b z) at h₃
  have val : step (link e i) z = v e.a • up e.b (up e.c z) +
      v e.b • up e.a (up e.c z) + v e.c • up e.a (up e.b z) := by
    simp only [step_link,v,dir,ite_smul,one_smul,zero_smul]
  rw [val,← h₁,← h₂,← h₃]
  rw [← add_assoc,← add_assoc,add_assoc (contract _ _),plus_self,add_zero,
    add_assoc (contract _ _),plus_self,add_zero]
  rfl

end Cubic
#print axioms Cubic.cartan_atom
