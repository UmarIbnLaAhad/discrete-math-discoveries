module
public import Dense50.Walsh
public import Dense50.Blocks
public import Dense50.HalfBall
public import Dense50.BlockNumbersTie
/-! Control the entire high-degree contribution meeting any one bit.
Correlation 1/12 allows us to include all levels above one in the bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50.Lower
variable {I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] [DecidableEq D]

def damp : ℝ := 1/12

lemma scaled_order (n : ℕ) (h : 2 ≤ n) :
    (n:ℝ)*damp^n ≤ 2*damp^2 := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ',Nat.cast_succ,← mul_assoc]
    refine le_trans ?_ ih
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by norm_num [damp]) _)
    have t : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    unfold damp
    linarith

omit [DecidableEq I] in
lemma maj_perm (x : Cube I) (e : Equiv.Perm I) : maj (x ∘ e) = maj x := by
  have f : wt (x ∘ e) = wt x := by
    unfold wt
    have h : (univ.filter (fun i => (x ∘ e) i ≠ 0)).map e.toEmbedding =
        (univ.filter (fun i => x i ≠ 0)) := by
      ext i
      simp [mem_map_equiv]
    exact (card_map _).symm.trans (congrArg card h)
  unfold maj
  rw [f]

lemma coeff_perm (e : Equiv.Perm I) (s : Finset I) :
    coeff maj (s.map e.toEmbedding) = coeff maj s := by
  unfold coeff expect
  let a : Cube I ≃ Cube I := e.symm.arrowCongr (Equiv.refl F)
  apply Fintype.sum_equiv a
  intro x
  have he : a x = x ∘ e := by rfl
  have w : wal (s.map e.toEmbedding) x = wal s (x ∘ e) := by rw [wal,prod_map];rfl
  simp only [he,w,maj_perm,uni]

def high (s : Finset I) : ℝ := if 2 ≤ s.card then damp^s.card*coeff maj s^2 else 0
def loadAt (i : I) := ∑ s : Finset I, if i ∈ s then high s else 0

lemma high_nonneg (s : Finset I) : 0 ≤ high s := by
  have e : 0 < damp := by norm_num [damp]
  unfold high
  split <;> positivity

lemma equal_load (i j : I) : loadAt i = loadAt j := by
  let e := Equiv.swap i j
  unfold loadAt
  apply Fintype.sum_equiv e.finsetCongr
  intro s
  change _ = if j ∈ s.map e.toEmbedding then high (s.map e.toEmbedding) else 0
  rw [show high (s.map e.toEmbedding) = high s by
    unfold high
    rw [card_map,coeff_perm]]
  simp only [mem_map_equiv,show e.symm j=i by simp [e]]

lemma total_maj (I : Type) [Fintype I] [DecidableEq I] :
    (∑ s : Finset I, coeff maj s ^ 2) = 1 := by
  rw [parseval]
  have h (x : Cube I) : maj x ^ 2 = 1 := by unfold maj; split <;> norm_num
  simp only [h,expect_one]

lemma load_bound (i : I) :
    (Fintype.card I:ℝ) * loadAt i ≤ 2*damp^2 := by
  calc
    _ = ∑ j : I, loadAt j := by simp only [equal_load _ i,sum_const,card_univ,nsmul_eq_mul]
    _ = ∑ s : Finset I, (s.card : ℝ)*high s := by
      unfold loadAt
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      simp
    _ ≤ ∑ s : Finset I, 2*damp^2*coeff maj s^2 := by
      apply sum_le_sum
      intro s _
      unfold high
      split
      next h =>
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (scaled_order _ h) (sq_nonneg _)
      · rw [mul_zero]
        positivity
    _ = _ := by rw [←mul_sum,total_maj,mul_one]

def hit (x : Cube I) := univ.filter fun i => x i ≠ 0

omit [DecidableEq I] in
lemma wal_miss (x : Cube I) (s : Finset I)
    (e : Disjoint s (hit x)) : wal s x = 1 := by
  unfold wal
  apply prod_eq_one
  intro i hi
  have g : i ∉ hit x := disjoint_left.mp e hi
  simp [hit] at g
  simp [sg,g]

lemma tail_charge (x : Cube I) :
    (Fintype.card I:ℝ) * (∑ s : Finset I, high s * (1 - wal s x)) ≤
      4*damp^2*(wt x:ℝ) := by
  have a (s : Finset I) :
      high s * (1-wal s x) ≤ 2*(∑ i ∈ hit x, if i ∈ s then high s else 0) := by
    by_cases e : Disjoint s (hit x)
    · rw [wal_miss x s e,sub_self,mul_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => ite_nonneg (high_nonneg _) le_rfl)
    obtain ⟨i,hi,hu⟩ := not_disjoint_iff.mp e
    have k : high s ≤ ∑ j ∈ hit x, if j ∈ s then high s else 0 := by
      simpa only [ite_eq_left hi] using
        (single_le_sum (f:=fun j => if j ∈ s then high s else 0)
          (fun _ _ => ite_nonneg (high_nonneg _) le_rfl) hu)
    have z := (abs_le.mp (abs_wal s x).le).1
    linarith only [k,mul_le_mul_of_nonneg_left z (high_nonneg s)]
  have v := sum_le_sum (s:=univ) fun s _ => a s
  rw [←mul_sum,sum_comm (f:=fun (s : Finset I) (i : I) => if i ∈ s then high s else 0)] at v
  have c := sum_le_sum (s:=hit x) fun i _ => load_bound i
  rw [←mul_sum,sum_const,nsmul_eq_mul] at c
  unfold loadAt at c
  change (Fintype.card I:ℝ)*_ ≤ 4*damp^2*((hit x).card:ℝ)
  linarith only [mul_le_mul_of_nonneg_left v (by positivity : 0≤(Fintype.card I:ℝ)),c]

#print axioms tail_charge
end Dense50.Lower
