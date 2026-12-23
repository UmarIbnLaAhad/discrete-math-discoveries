module
public import Support50.Sections
public import Support50.Rate
/-! Three disjoint faces covering all but linearly many coordinates.
The three downsets can differ. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section

open Finset
namespace Support50

variable {n : ℕ} {i : Fin n} {U : J n} {A B C : Family n}

def Packed (U : J n) (A B C : Family n) : Prop :=
  ∃ X ∈ A, ∃ Y ∈ B, ∃ Z ∈ C, Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
    ((A.card * B.card * C.card : ℕ) : ℝ) * H^U.card ≤ 8^U.card * H^(X.card+Y.card+Z.card)

lemma Packed.swap (p : Packed U A B C) : Packed U B A C := by
  obtain ⟨x,hx,y,hy,z,hz,a,b,c,k⟩ := p
  refine ⟨y,hy,x,hx,z,hz,a.symm,c,b,?_⟩
  rw [mul_comm B.card, add_comm y.card]
  exact k

lemma Packed.rotate (p : Packed U A B C) : Packed U B C A := by
  obtain ⟨x,hx,y,hy,z,hz,a,b,c,k⟩ := p
  refine ⟨y,hy,z,hz,x,hx,c,a.symm,b.symm,?_⟩
  rwa [mul_comm _ A.card,← mul_assoc,add_comm _ x.card,← add_assoc]

def Universal (U : J n) : Prop :=
  ∀ (A B C : Family n), Good U A → Good U B → Good U C → Packed U A B C

lemma choose_one (hi : i ∉ U) (ih : Universal U)
    (gA : Good (insert i U) A) (gB : Good (insert i U) B) (gC : Good (insert i U) C)
    (e : A.card * B.card * C.card ≤ 8*((high i A).card*(low i B).card*(low i C).card)) :
    Packed (insert i U) A B C := by
  have p : 0 < (high i A).card := by
    by_contra! h
    rw [show (high i A).card=0 by omega] at e
    have h0 := Nat.mul_pos (Nat.mul_pos gA.positive gB.positive) gC.positive
    simp only [zero_mul,mul_zero] at e
    omega
  obtain ⟨x,hx,y,hy,z,hz,a,b,c,k⟩ :=
    ih _ _ _ (gA.child_high hi p) (gB.child_low hi) (gC.child_low hi)
  obtain ⟨xa,xb⟩ := high_iff.mp hx
  obtain ⟨ya,yb⟩ := low_iff.mp hy
  obtain ⟨za,zb⟩ := low_iff.mp hz
  refine ⟨insert i x,xa,y,ya,z,za,disjoint_insert_left.mpr ⟨yb,a⟩,
    disjoint_insert_left.mpr ⟨zb,b⟩,c,?_⟩
  rw [card_insert_of_notMem hi,card_insert_of_notMem xb,
    show x.card+1+y.card+z.card=x.card+y.card+z.card+1 by omega, pow_succ,pow_succ,pow_succ]
  have hp := H_pos
  have h0 : ((A.card * B.card * C.card : ℕ) : ℝ) ≤
      8*(((high i A).card*(low i B).card*(low i C).card:ℕ):ℝ) := by exact_mod_cast e
  linarith only [mul_le_mul_of_nonneg_right h0 (show 0 ≤ H^U.card*H by positivity),
    mul_le_mul_of_nonneg_right k (show 0 ≤ 8*H by positivity)]

lemma choose_none (hi : i ∉ U) (ih : Universal U)
    (gA : Good (insert i U) A) (gB : Good (insert i U) B) (gC : Good (insert i U) C)
    (e : H*((A.card * B.card * C.card:ℕ):ℝ) ≤ 8*(((low i A).card*(low i B).card*(low i C).card:ℕ):ℝ)) :
    Packed (insert i U) A B C := by
  obtain ⟨x,hx,y,hy,z,hz,a,b,c,k⟩ :=
    ih _ _ _ (gA.child_low hi) (gB.child_low hi) (gC.child_low hi)
  refine ⟨x,(low_iff.mp hx).1,y,(low_iff.mp hy).1,z,(low_iff.mp hz).1,a,b,c,?_⟩
  rw [card_insert_of_notMem hi, pow_succ, pow_succ]
  have hp := H_pos
  linarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ H^U.card by positivity),k]

theorem disjoint_cover (U : J n) : Universal U := by
  induction U using Finset.induction_on with
  | empty =>
    intro A B C a b c
    rw [a.nil,b.nil,c.nil]
    exact ⟨∅,by simp,∅,by simp,∅,by simp,by simp⟩
  | @insert i U hi ih =>
    intro A B C a b c
    have e := split_three (a.low_pos i) (b.low_pos i) (c.low_pos i)
      (a.ratio i) (b.ratio i) (c.ratio i)
    rw [split_card,split_card,split_card] at e
    rcases e with h | h | h | h
    · exact choose_none hi ih a b c h
    · exact choose_one hi ih a b c h
    · exact (choose_one hi ih b a c (by linarith only [h])).swap
    · exact (choose_one hi ih c a b (by linarith only [h])).rotate
