module

public import Quad.CycleDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
namespace Quad.Cycle
open Finset
variable {r t : ℕ}

private theorem label_step_inj (lab : Labels r t) (J : Blocks r (2*t+1)) (i : Pos t) :
    Set.InjOn (fun a : ℕ => label lab J (i + (↑(2*a+1 : ℕ) : Pos t))) ↑(range t) := by
  intro a ha b hb he
  have h : i + (↑(2*a+1 : ℕ) : Pos t) = i + (↑(2*b+1 : ℕ) : Pos t) :=
    (lab J).injective (Subtype.ext he)
  have hc := congrArg ZMod.val (add_left_cancel h)
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  rw [ZMod.val_natCast_of_lt (show 2*a+1 < 2*t+1 by omega),
    ZMod.val_natCast_of_lt (show 2*b+1 < 2*t+1 by omega)] at hc
  omega

theorem edges_card {r t : ℕ} (lab : Labels r t) (J : Blocks r (2*t+1)) (i : Pos t) :
    (edges lab J i).card = t := by
  rw [edges,card_image_of_injOn (label_step_inj lab J i),card_range]

private def alternate (b : Pos t → F) (i : Pos t) :=
  ∏ a ∈ range t, b (i + (↑(2*a+1 : ℕ) : Pos t))

private theorem edge_product (lab : Labels r t) (x : Vec r) (J : Blocks r (2*t+1))
    (i : Pos t) :
    mono x (edges lab J i) = alternate (fun j => x (label lab J j)) i := by
  rw [mono,edges,prod_image (label_step_inj lab J i)]
  rfl

/-- A product of t+1 alternate labels, read from its two ends. -/
private theorem shift (b : Pos t → F) (i : Pos t) :
    b i * alternate b i = b (i+1) * alternate b (i+1+1) := by
  let f (a : ℕ) := b (i + (↑(2*a+1 : ℕ) : Pos t))
  have h₀ : f 0 = b (i+1) := by simp [f]
  have ht : f t = b i := by
    unfold f
    rw [ZMod.natCast_self,add_zero]
  have h₁ (a : ℕ) : f (a+1) = b (i+1+1 + (↑(2*a+1 : ℕ) : Pos t)) := by
    unfold f
    congr 1
    push_cast
    ring
  have he := (prod_range_succ f t).symm.trans (prod_range_succ' f t)
  rw [ht,h₀] at he
  simp only [h₁] at he
  rw [mul_comm,mul_comm (b (i+1))]
  exact he

private theorem consecutive_pairs (f : ℕ → F) (k : ℕ) :
    (∏ j ∈ range (2*k), f (j+1)) =
      (∏ j ∈ range k, f (2*j+1)) * ∏ j ∈ range k, f (2*j+2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega,prod_range_succ,prod_range_succ,
      ih,prod_range_succ _ k,prod_range_succ _ k]
    ring

private theorem alternate_pair (b : Pos t → F) (i : Pos t) :
    b i * alternate b i * alternate b (i+1) =
      ∏ j ∈ range (2*t+1), b (i + (j:Pos t)) := by
  let f (j : ℕ) := b (i + (j:Pos t))
  have h₀ : f 0 = b i := by simp [f]
  have h₂ (a : ℕ) : f (2*a+2) = b (i+1 + (↑(2*a+1 : ℕ) : Pos t)) := by
    unfold f
    congr 1
    push_cast
    ring
  rw [prod_range_succ' f (2*t),consecutive_pairs f t,h₀]
  simp only [h₂]
  change b i * alternate b i * alternate b (i+1) =
    (alternate b i * alternate b (i+1)) * b i
  ring

private theorem all_labels (lab : Labels r t) (x : Vec r) (J : Blocks r (2*t+1))
    (i : Pos t) :
    (∏ j ∈ range (2*t+1), x (label lab J (i + (j:Pos t)))) = mono x J.val := by
  unfold mono
  refine prod_bij (fun j _ => label lab J (i+(j:Pos t))) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun j _ => (lab J _).property
  · intro a ha b hb he
    have h : i + (a : Pos t) = i + (b : Pos t) := (lab J).injective (Subtype.ext he)
    have hp := congrArg ZMod.val (add_left_cancel h)
    rwa [ZMod.val_natCast_of_lt (mem_range.mp ha),
      ZMod.val_natCast_of_lt (mem_range.mp hb)] at hp
  · intro j hj
    let z := (lab J).symm ⟨j,hj⟩ - i
    refine ⟨z.val,mem_range.mpr (ZMod.val_lt _),?_⟩
    rw [ZMod.natCast_zmod_val]
    unfold label z
    rw [add_sub_cancel,(lab J).apply_symm_apply]

private theorem polar_term (u v s t : F) :
    u*v + s*t = (u+s)*(v+t) + u*(v+t) + (u+s)*v := by
  calc
    _ = u*v + s*t + (u*t+u*t) + (s*v+s*v) + (u*v+u*v) := by
      rw [twice,twice,twice]
      simp
    _ = _ := by ring

/-- The two mixed terms cancel after shifting indices around the cycle. -/
private theorem polar_cycle (b z w : Pos t → F) (a : F)
    (h : ∀ i, z i + w i = a * alternate b i) :
    (∑ i, b i * (z i * z (i+1) + w i * w (i+1))) =
      ∑ i, b i * (a * alternate b i) * (a * alternate b (i+1)) := by
  let U (i : Pos t) := b i * z i * (a * alternate b (i+1))
  let V (i : Pos t) := b i * (a * alternate b i) * z (i+1)
  have hv (i) : V i = U (i+1) := by
    unfold V U
    calc
      _ = (b i * alternate b i) * (a * z (i+1)) := by ring
      _ = _ := by rw [shift]; ring
  have hs : ∑ i, V i = ∑ i, U i :=
    Fintype.sum_equiv (Equiv.addRight 1) V U hv
  have eq (i) : b i * (z i * z (i+1) + w i * w (i+1)) =
      b i * (a * alternate b i) * (a * alternate b (i+1)) + U i + V i := by
    rw [polar_term,h,h]
    unfold U V
    ring
  simp only [eq,sum_add_distrib,hs,add_assoc,twice,add_zero]

private theorem eval_cycle (lab : Labels r t) (a : Blocks r (2*t+1) → F) (x : Vec r)
    (z w : Domain r t) (he : z + w = testVec lab a x) (J : Blocks r (2*t+1)) :
    (∑ i, x (label lab J i) * (z J i * z J (i+1) + w J i * w J (i+1))) =
      a J * mono x J.val := by
  let b (i : Pos t) := x (label lab J i)
  have he' (i) : z J i + w J i = a J * alternate b i := by
    have e := congrFun (congrFun he J) i
    simp only [Pi.add_apply,testVec,edge_product] at e
    exact e
  rw [polar_cycle b (z J) (w J) (a J) he']
  have h (i) : b i * (a J * alternate b i) * (a J * alternate b (i+1)) =
      a J * mono x J.val := by
    calc
      _ = (a J * a J) * (b i * alternate b i * alternate b (i+1)) := by ring
      _ = _ := by rw [square,alternate_pair,all_labels]
  simp only [h,sum_const,card_univ]
  have hcard : Fintype.card (Pos t) = 2*t+1 := ZMod.card _
  rw [hcard,add_smul,one_smul,mul_smul,two_smul,twice,zero_add]

private theorem dot_sum {ι : Type} [Fintype ι] (x : Vec r) (f : ι → Vec r) :
    dot x (∑ i, f i) = ∑ i, dot x (f i) := by
  have ev (j : Fin r) : (∑ i, f i) j = ∑ i, f i j := by
    exact Finset.sum_apply j univ f
  simp only [dot, ev, mul_sum]
  rw [sum_comm]

private theorem dot_Q (lab : Labels r t) (x : Vec r) (z : Domain r t) :
    dot x (Q lab z) = ∑ J, ∑ i, x (label lab J i) * (z J i * z J (i+1)) := by
  rw [Q,dot_sum]
  apply sum_congr rfl
  intro J _
  rw [dot_sum]
  apply sum_congr rfl
  intro i _
  simp [dot,Pi.single_apply,mul_ite]

/-- Evaluate the sum of two graph points whose first component equals
the test vector. Only the full block monomials survive. -/
theorem test_pair {r t : ℕ} (ht : 1 ≤ t) (lab : Labels r t)
    (a : Blocks r (2*t+1) → F) (x : Vec r) (z w : Domain r t)
    (he : z + w = testVec lab a x) :
    dot x (Q lab z + Q lab w) = ∑ J, a J * mono x J.val := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  have e : dot x (Q lab z + Q lab w) = dot x (Q lab z) + dot x (Q lab w) := by
    simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]
  rw [e,dot_Q,dot_Q,← sum_add_distrib]
  refine sum_congr rfl (fun J _ => ?_)
  simpa only [mul_add,sum_add_distrib] using eval_cycle lab a x z w he J

end Quad.Cycle

#print axioms Quad.Cycle.edges_card
#print axioms Quad.Cycle.test_pair

