module
public import Dense50.Blocks
public import Dense50.Ramp
/-! The expectation of the test after independent block sampling. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50.Lower
variable {I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] [DecidableEq D]

omit [DecidableEq I] in
lemma expect_sign (p : Point I) (f : I → ℝ) (b : Bool) :
    expect p (fun x => signProb (f x) b) = signProb (expect p f) b := by
  have e (x : I) : p.p x * signProb (f x) b =
      (p.p x + signBit b * (p.p x*f x))/2 := by unfold signProb; ring
  simp only [expect,e,←sum_div,sum_add_distrib,←mul_sum,p.law.2]
  rfl

omit [DecidableEq I] in
lemma expect_mult (p : Point I) (f : I → ℝ) (c : ℝ) :
    expect p (fun x => f x * c) = expect p f * c := by
  simp only [expect,sum_mul,mul_assoc]

omit [DecidableEq I] in
lemma expect_linear (p : Point I) (f : I → ℝ) (a b : ℝ) :
    expect p (fun x => a*f x + b) = a*expect p f + b := by
  simp only [expect,mul_add,sum_add_distrib,←sum_mul,p.law.2,one_mul,
    mul_left_comm _ a,←mul_sum]

omit [DecidableEq I] in
lemma expect_mem (p : Point I) (f : I → ℝ) (h : ∀ x, |f x| ≤ 1) :
    |expect p f| ≤ 1 := by
  unfold expect
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=p.p) ?_).trans p.law.2.le)
  intro x _
  rw [abs_mul,abs_of_nonneg (p.law.1 x)]
  exact mul_le_of_le_one_right (p.law.1 x) (h x)

omit [DecidableEq I] in
theorem ramp_expect (p : Point I) (f : D → I → ℝ) (M : ℝ) :
    expect (independentBlocks D p) (fun x => ramp (fun i => f i (x i)) M) =
      ramp (fun i => expect p (f i)) M := by
  unfold ramp
  rw [expect_sum]
  apply sum_congr rfl
  intro s _
  rw [expect_mult,block_factor p (fun i a => signProb (f i a) (s i))]
  simp only [expect_sign]

def weightAll (x : D → Cube J) : ℝ := ∑ i, (wt (x i):ℝ)

omit [DecidableEq J] [DecidableEq D] in
lemma weight_limits (x : D → Cube J) :
    0 ≤ weightAll x ∧ weightAll x ≤ (Fintype.card D:ℝ)*Fintype.card J := by
  constructor
  · unfold weightAll; positivity
  · have k (i : D) (_ : i ∈ univ) :
        (wt (x i):ℝ) ≤ Fintype.card J := Nat.cast_le.mpr
        (card_le_univ _)
    simpa only [weightAll,sum_const,nsmul_eq_mul,card_univ] using sum_le_sum k

def bigTest (g : Cube J → ℝ) (M : ℝ) (x : D → Cube J) :=
  ramp (fun i => g (x i)) M

def smallTest (g : Cube J → ℝ) (x : D → Cube J) :=
  (∑ i, g (x i)) * (1/(2*Fintype.card D)) + 1/2

omit [DecidableEq D] [DecidableEq J] [Fintype J] in
lemma small_range [Nonempty D] (g : Cube J → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (x : D → Cube J) : 0 ≤ smallTest g x ∧ smallTest g x ≤ 1 := by
  let r : ℝ := Fintype.card D
  have hr : 0 < r := Nat.cast_pos.mpr Fintype.card_pos
  have l : |∑ i, g (x i)| ≤ r := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have k := sum_le_sum (s:=univ) (fun i _ => hg (x i))
    simpa only [sum_const,nsmul_eq_mul,card_univ,mul_one] using k
  have k : |(∑ i,g (x i)) * (1/(2*r))| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos (show 0 < 1/(2*r) by positivity)]
    exact (mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ 1/(2*r))).trans_eq (by field_simp)
  unfold smallTest
  unfold r at k
  constructor <;> linarith only [(abs_le.mp k).1,(abs_le.mp k).2]

lemma small_expect (p : Point (Cube J)) (g : Cube J → ℝ) (v : D → Cube J) :
    expect (independentBlocks D p) (fun x => smallTest g (v+x)) =
      (∑ i, expect p (fun y => g (v i+y))) * (1/(2*Fintype.card D)) + 1/2 := by
  have h := expect_linear (independentBlocks D p)
     (fun x => ∑ i,g (v i+x i)) (1/(2*Fintype.card D)) (1/2)
  rw [expect_sum] at h
  have e (j : D) : expect (independentBlocks D p) (fun x => g (v j+x j)) =
      expect p (fun y => g (v j + y)) := block_coordinate p j (fun y => g (v j+y))
  simpa only [smallTest,Pi.add_apply,e,mul_comm (1/(2*(Fintype.card D:ℝ)))] using h

#print axioms ramp_expect
end Dense50.Lower
