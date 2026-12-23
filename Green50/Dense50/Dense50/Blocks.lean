module
public import Dense50.LowerModel
public import Mathlib.Algebra.BigOperators.Ring.Finset
/-! Independent blocks, product sets and convolution. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50.Lower
variable {I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] [DecidableEq D]

def independentBlocks (J : Type) [Fintype J] [DecidableEq J] (p : Point I) :
    Point (J → I) where
  p x := ∏ j, p.p (x j)
  law := by
    refine ⟨fun _ => prod_nonneg fun _ _ => p.law.1 _,?_⟩
    rw [← Fintype.prod_sum (fun _ : J => p.p)]
    simp [p.law.2]

omit [DecidableEq I] in
lemma block_factor (p : Point I) (f : J → I → ℝ) :
    expect (independentBlocks J p) (fun x => ∏ j, f j (x j)) =
      ∏ j, expect p (f j) := by
  unfold expect
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib]
  rfl

omit [DecidableEq I] in
lemma expect_one (p : Point I) : expect p (fun _ => 1) = 1 := by
  simpa [expect] using p.law.2

omit [DecidableEq I] in
lemma expect_flat (p : Point I) (c : ℝ) : expect p (fun _ => c) = c := by
  rw [expect,←sum_mul,p.law.2,one_mul]

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma expect_sum (p : Point I) (s : Finset J) (f : I → J → ℝ) :
    expect p (fun x => ∑ j ∈ s, f x j) = ∑ j ∈ s, expect p (fun x => f x j) := by
  simp only [expect,mul_sum]
  rw [sum_comm]

omit [DecidableEq I] in
lemma block_coordinate (p : Point I) (i : J) (f : I → ℝ) :
    expect (independentBlocks J p) (fun x => f (x i)) = expect p f := by
  let g (j : J) (x : I) := if j=i then f x else 1
  have h (x : J → I) : (∏ j, g j (x j)) = f (x i) := by
    rw [prod_eq_single i]
    · simp [g]
    · intro b _ hb
      simp [g,hb]
    · simp
  have e := block_factor p g
  rw [funext h] at e
  rw [e,prod_eq_single i]
  · simp [g]
  · intro b _ hb
    simp only [g,ite_eq_right hb,expect_one]
  · simp

def setBlocks (J : Type) [Fintype J] [DecidableEq J] (A : Finset I) : Finset (J → I) :=
  Fintype.piFinset (fun _ => A)

omit [Fintype I] [DecidableEq I] in
lemma block_size (J : Type) [Fintype J] [DecidableEq J] (A : Finset I) :
    (setBlocks J A).card = A.card^Fintype.card J := by
  rw [setBlocks,Fintype.card_piFinset,prod_const,card_univ]

omit [Fintype I] [DecidableEq I] in
lemma blocks_ne (J : Type) [Fintype J] [DecidableEq J] {A : Finset I}
    (h : A.Nonempty) : (setBlocks J A).Nonempty :=
  ⟨fun _ => h.choose,Fintype.mem_piFinset.mpr (fun _ => h.choose_spec)⟩

lemma unif_mass {A : Finset I} (h : A.Nonempty) (x : I) :
    (unifOn h).p x = if x ∈ A then (A.card:ℝ)⁻¹ else 0 := by
  let : Nonempty A := h.to_subtype
  change push (fun y : A => (y:I)) (uni A).p x = _
  by_cases e : x ∈ A
  · rw [push,sum_eq_single (⟨x,e⟩:A)]
    · simp [e,uni]
    · intro y _ hy
      exact ite_eq_right (fun m => hy (Subtype.ext m))
    · simp
  · rw [push,ite_eq_right e]
    apply sum_eq_zero
    intro y _
    have k : (y:I) ≠ x := fun m => e (m ▸ y.property)
    simp [k]

lemma unif_blocks (J : Type) [Fintype J] [DecidableEq J] {A : Finset I}
    (h : A.Nonempty) : unifOn (blocks_ne J h) = independentBlocks J (unifOn h) := by
  ext x
  rw [unif_mass,block_size,Nat.cast_pow,←inv_pow]
  change _ = ∏ j, (unifOn h).p (x j)
  by_cases b : x ∈ setBlocks J A
  · have d : ∀ j, x j ∈ A := Fintype.mem_piFinset.mp b
    simp only [ite_eq_left b,unif_mass,ite_eq_left (d _),prod_const,card_univ]
  · have d : ¬ ∀ j, x j ∈ A := fun u => b (Fintype.mem_piFinset.mpr u)
    push Not at d
    obtain ⟨j,hj⟩ := d
    rw [ite_eq_right b]
    exact (prod_eq_zero (mem_univ j) (by rw [unif_mass,ite_eq_right hj])).symm

lemma unif_map {A : Finset I} (h : A.Nonempty) (e : I ≃ J)
    (f : J → ℝ) :
    expect (unifOn (A:=A.map e.toEmbedding) h.map) f =
      expect (unifOn h) (fun x => f (e x)) := by
  unfold expect
  symm
  apply Fintype.sum_equiv e
  intro x
  simp [unif_mass]

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

lemma blocks_plus (J : Type) [Fintype J] [DecidableEq J] (p q : Point G) :
    independentBlocks J (p+q) = independentBlocks J p + independentBlocks J q := by
  ext t
  simp only [add_eq_plus,Point.plus_formula,independentBlocks,Pi.add_apply]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => prod_mul_distrib

omit [Module (ZMod 2) G] in
lemma blocks_zero (J : Type) [Fintype J] [DecidableEq J] :
    independentBlocks J (0 : Point G) = 0 := by
  ext x
  change ∏ j, (if x j = 0 then (1:ℝ) else 0) = (if x = 0 then 1 else 0)
  by_cases h : x=0
  · simp [h]
  have d : ¬∀ j, x j = 0 := fun a => h (funext a)
  push Not at d
  obtain ⟨i,hi⟩ := d
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ i) (by simp [hi])

omit [DecidableEq I] in
lemma blocks_sum (J : Type) [Fintype J] [DecidableEq J] (a : I → Point G) :
    (∑ i, independentBlocks J (a i)) = independentBlocks J (∑ i, a i) := by
  let f : Point G →+ Point (J → G) :=
    ⟨⟨independentBlocks J,blocks_zero J⟩,blocks_plus J⟩
  exact (map_sum f a univ).symm

#print axioms blocks_sum
end Dense50.Lower
