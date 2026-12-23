module
public import Dense50.LowerModel

/-! Real Walsh analysis for finite binary cubes, including noise smoothing. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Dense50.Lower

variable {I : Type} [Fintype I] [DecidableEq I]

lemma sg_add (a b : F) : sg (a+b) = sg a * sg b := by
  have h : ∀ x : F, x = 0 ∨ x = 1 := by decide
  rcases h a with rfl|rfl <;> rcases h b with rfl|rfl <;>
    simp [sg]

omit [Fintype I] [DecidableEq I] in
theorem wal_add (s : Finset I) (x y : Cube I) :
    wal s (x+y) = wal s x * wal s y := by
  simp only [wal,Pi.add_apply,sg_add,prod_mul_distrib]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem wal_zero (s : Finset I) : wal s (0 : Cube I) = 1 := by
  simp [wal,sg]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem wal_empty (x : Cube I) : wal ∅ x = 1 := by
  simp [wal]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem wal_singleton (i : I) (x : Cube I) : wal {i} x = sg (x i) := by
  simp [wal]

omit [Fintype I] [DecidableEq I] in
theorem wal_sq (s : Finset I) (x : Cube I) : wal s x ^ 2 = 1 := by
  rw [sq,← wal_add,twice_zero,wal_zero]

omit [Fintype I] [DecidableEq I] in
theorem abs_wal (s : Finset I) (x : Cube I) : |wal s x| = 1 := by
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_one] using congrArg Real.sqrt (wal_sq s x)

omit [Fintype I] in
theorem wal_bit (s : Finset I) (i : I) :
    wal s (Pi.single i (1 : F)) = if i ∈ s then -1 else 1 := by
  have e (j : I) : sg ((Pi.single i (1 : F) : Cube I) j) = if j = i then -1 else 1 := by
    by_cases h : j = i <;> simp [sg,h]
  simp only [wal,e,prod_ite_eq']

theorem fourier_add (p q : Point (Cube I)) (s : Finset I) :
    fourier (p+q) s = fourier p s * fourier q s := by
  unfold fourier expect
  rw [add_eq_plus]
  simp only [Point.plus,Point.image,Point.pair,Sharp.FB.pushed_expectation,
    Fintype.sum_prod_type,Sharp.FB.independent,wal_add,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

@[simp] theorem fourier_zero (s : Finset I) : fourier (0 : Point (Cube I)) s = 1 := by
  change fourier (unitLaw _) s = _
  simp [fourier,expect,unitLaw,ite_mul]

theorem fourier_sum_finset {J : Type} (A : Finset J) (a : J → Point (Cube I))
    (s : Finset I) : fourier (∑ j ∈ A, a j) s = ∏ j ∈ A, fourier (a j) s := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert j A hj ih => rw [sum_insert hj,prod_insert hj,fourier_add,ih]

theorem fourier_sum {J : Type} [Fintype J] (a : J → Point (Cube I)) (s : Finset I) :
    fourier (∑ j, a j) s = ∏ j, fourier (a j) s :=
  fourier_sum_finset univ a s

omit [DecidableEq I] in
/-- Factor the weighted Walsh sum coordinate by coordinate. -/
private lemma wal_kernel (ρ : ℝ) (x y : Cube I) :
    (∑ s : Finset I, ρ^s.card * (wal s x * wal s y)) =
      ∏ i, (1 + ρ * sg (x i+y i)) := by
  rw [prod_one_add,powerset_univ]
  simp only [wal,sg_add,prod_mul_distrib,prod_const]

theorem wal_dual (x y : Cube I) :
    (∑ s : Finset I, wal s x * wal s y) =
      if x=y then (Fintype.card (Cube I) : ℝ) else 0 := by
  have e := wal_kernel 1 x y
  simp only [one_pow,one_mul] at e
  rw [e]
  split
  next h =>
    subst y
    norm_num [sg,Cube,F,ZMod.card]
  next h =>
    obtain ⟨j,hj⟩ := not_forall.mp (fun he : ∀ j, x j = y j => h (funext he))
    have hm : x j + y j ≠ 0 := fun he => hj (add_right_cancel (he.trans (twice_zero (y j)).symm))
    exact prod_eq_zero (mem_univ j) (by simp [sg,hm])

theorem wal_inversion (f : Cube I → ℝ) (x : Cube I) :
    (∑ s, coeff f s * wal s x) = f x := by
  simp only [coeff,expect,sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ y, (uni (Cube I)).p y * f y * (∑ s, wal s y * wal s x) := by
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun s _ => by ring
    _ = _ := by
      simp only [wal_dual,mul_ite,mul_zero,Fintype.sum_ite_eq',uni]
      rw [mul_right_comm,inv_mul_cancel₀ (by positivity),one_mul]

theorem parseval (f : Cube I → ℝ) :
    (∑ s : Finset I, coeff f s ^ 2) = expect (uni (Cube I)) (fun x => f x ^ 2) := by
  calc
    _ = ∑ s, coeff f s * ∑ x, (uni (Cube I)).p x * (f x * wal s x) := by
      simp only [sq,coeff,expect]
    _ = _ := by
      simp only [mul_sum,expect]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      calc
        _ = (uni (Cube I)).p x * f x * (∑ s, coeff f s * wal s x) := by
          rw [mul_sum]
          exact sum_congr rfl fun s _ => by ring
        _ = _ := by rw [wal_inversion]; ring

theorem expect_shift (p : Point (Cube I)) (f : Cube I → ℝ) (v : Cube I) :
    expect p (fun x => f (v+x)) = ∑ s, coeff f s * fourier p s * wal s v := by
  have e (x : Cube I) : f (v+x) = ∑ s, coeff f s * wal s (v+x) := (wal_inversion f _).symm
  simp only [expect,e,wal_add,mul_sum,fourier,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by ring

/-- Orthogonality of the Walsh characters for the uniform measure. -/
theorem coeff_wal (t s : Finset I) :
    coeff (wal t) s = if t=s then 1 else 0 := by
  split
  next h =>
    subst t
    simp only [coeff,expect,← sq,wal_sq,mul_one,(uni (Cube I)).law.2]
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp (fun e : ∀ i, i ∈ t ↔ i ∈ s => h (Finset.ext e))
    let u : Cube I := Pi.single i (1:F)
    have hm : wal t u * wal s u = -1 := by
      simp only [u,wal_bit]
      by_cases ht : i ∈ t <;> by_cases hs : i ∈ s <;> simp [ht,hs] at hi ⊢
    have hflip (x : Cube I) : wal t (u+x) * wal s (u+x) = -(wal t x * wal s x) := by
      rw [wal_add,wal_add,mul_mul_mul_comm,hm,neg_one_mul]
    have he := Point.sum_flip (fun x : Cube I =>
      (Fintype.card (Cube I) : ℝ)⁻¹ * (wal t x * wal s x)) u
    simp only [hflip,mul_neg,sum_neg_distrib] at he
    simp only [coeff,expect,uni]
    linarith only [he]

/-- Noise with correlation ρ, given here by its Walsh expansion.
The kernel formula below yields the independent bit-flip interpretation. -/
def noise (ρ : ℝ) (f : Cube I → ℝ) (x : Cube I) : ℝ :=
  ∑ s : Finset I, ρ^s.card * coeff f s * wal s x

theorem coeff_noise (ρ : ℝ) (f : Cube I → ℝ) (s : Finset I) :
    coeff (noise ρ f) s = ρ^s.card * coeff f s := by
  rw [coeff,expect]
  simp only [noise,sum_mul,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ t : Finset I, ρ^t.card * coeff f t * coeff (wal t) s := by
      refine sum_congr rfl fun t _ => ?_
      have e : coeff (wal t) s = ∑ x, (uni (Cube I)).p x * (wal t x * wal s x) := rfl
      rw [e,mul_sum]
      exact sum_congr rfl fun x _ => by ring
    _ = _ := by simp [coeff_wal,mul_ite]

theorem noise_kernel (ρ : ℝ) (f : Cube I → ℝ) (x : Cube I) :
    noise ρ f x =
      ∑ y, (uni (Cube I)).p y * (∏ i, (1+ρ*sg (y i+x i))) * f y := by
  simp only [noise,coeff,expect,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← wal_kernel,mul_sum,sum_mul]
  exact sum_congr rfl fun s _ => by ring

theorem noise_one (ρ : ℝ) (x : Cube I) :
    noise ρ (fun _ => 1) x = 1 := by
  rw [show (fun _ : Cube I => (1:ℝ)) = wal ∅ by funext y; simp]
  simp [noise,coeff_wal,mul_ite,ite_mul]

theorem abs_noise_le {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    {f : Cube I → ℝ} (hf : ∀ x, |f x| ≤ 1) (x : Cube I) : |noise ρ f x| ≤ 1 := by
  have he := noise_one ρ x
  rw [noise_kernel] at he ⊢
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ he.le)
  refine sum_le_sum fun y _ => ?_
  have hk : 0 ≤ (uni (Cube I)).p y * (∏ i, (1+ρ*sg (y i+x i))) := by
    refine mul_nonneg ((uni (Cube I)).law.1 y) (prod_nonneg fun i _ => ?_)
    unfold sg
    split <;> linarith only [h₀,h₁]
  rw [abs_mul,abs_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left (hf y) hk

#print axioms wal_add
#print axioms fourier_sum
#print axioms parseval
#print axioms expect_shift
#print axioms coeff_noise
#print axioms abs_noise_le
end Dense50.Lower

