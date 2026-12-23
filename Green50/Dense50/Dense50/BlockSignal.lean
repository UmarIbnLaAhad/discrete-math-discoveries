module
public import Dense50.TailWalsh
public import Dense50.Assembly
/-! A quantitative drop on one primary block. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50.Lower
variable {I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] [DecidableEq D]

def gap (p : Point J) [Add J] (g : J → ℝ) (v : J) :=
  expect p g - expect p (fun x => g (v+x))

def signal (p : Point (Cube J)) (g : Cube J → ℝ) (x : Cube J) (s : Finset J) :=
  coeff g s * fourier p s * (1-wal s x)

lemma gap_eq (p : Point (Cube J)) (g : Cube J → ℝ) (x : Cube J) :
    gap p g x = ∑ s, signal p g x s := by
  have a := expect_shift p g 0
  simp only [zero_add,wal_zero,mul_one] at a
  rw [gap,a,expect_shift,←sum_sub_distrib]
  exact sum_congr rfl fun s _ => by unfold signal; ring

omit [DecidableEq J] in
lemma single_floor {n : Finset J → ℝ} {b : ℝ} (x : Cube J)
    (pos : ∀ s, 0 ≤ n s) (e : ∀ i ∈ hit x, b ≤ n {i}) :
    (wt x:ℝ)*b ≤ ∑ s, n s := by
  let m : J ↪ Finset J := ⟨fun i => {i},fun _ _ h => singleton_inj.mp h⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ ((hit x).map m)) (fun s _ _ => pos s))
  rw [sum_map]
  have h := (sum_le_sum (s:=hit x) (f:=fun _ => b) (g:=fun i => n {i}) e)
  rw [sum_const,nsmul_eq_mul] at h
  exact h

lemma all_one (p : Point (Cube J)) (one : ∀ i, fourier p {i} = 1)
    (s : Finset J) : fourier p s = 1 := by
  have u (i : J) : ∑ x, p.p x*(1-sg (x i)) = 0 := by
    have h := one i
    simp only [fourier,expect,wal_singleton] at h
    simp only [mul_sub,mul_one,sum_sub_distrib,p.law.2,h,sub_self]
  have z (x : Cube J) (hx : 0 < p.p x) : x=0 := by
    funext i
    have h (y : Cube J) (_ : y ∈ univ) : 0 ≤ p.p y*(1-sg (y i)) := by
      apply mul_nonneg (p.law.1 _)
      unfold sg
      split <;> norm_num
    have a := (sum_eq_zero_iff_of_nonneg h).mp (u i) x (mem_univ _)
    by_contra b
    change x i ≠ 0 at b
    simp only [sg,ite_eq_right b] at a
    linarith only [a,hx]
  unfold fourier expect
  refine (sum_congr rfl (g:=p.p) ?_).trans p.law.2
  intro x _
  rcases (p.law.1 x).eq_or_lt with e|e
  · simp [←e]
  · rw [z x e,wal_zero,mul_one]

structure Profile (p : I → Point (Cube J)) (i₀ : I) (a : I → ℝ) : Prop where
  odd : Odd (Fintype.card J)
  first : ∀ s : Finset J, s.Nonempty → fourier (p i₀) s = coeff maj s
  one : ∀ i j, fourier (p i) {j} = a i
  cap : ∀ i (s : Finset J), s.Nonempty → |fourier (p i) s| ≤ a i
  pos : ∀ i, 0 < a i

variable {p : I → Point (Cube J)} {i₀ : I} {a : I → ℝ}

lemma Profile.term (h : Profile p i₀ a) (s : Finset J) (n : s.Nonempty) :
    fourier (∑ i, p i) s = coeff maj s *
     ∏ i ∈ univ.erase i₀, fourier (p i) s := by
  rw [fourier_sum,←mul_prod_erase _ _ (mem_univ i₀),h.first s n]

lemma Profile.damped (h : Profile p i₀ a) (x : Cube J) :
    (wt x:ℝ) * (∏ i ∈ univ.erase i₀,a i) / 16 ≤
      (Fintype.card J:ℝ)*gap (∑ i,p i) (noise damp maj) x := by
  let q := ∏ i ∈ univ.erase i₀, a i
  have pq : 0 ≤ q := (prod_pos (s:=univ.erase i₀) (fun i _ => h.pos i)).le
  let n (s : Finset J) :=
    signal (∑ i,p i) (noise damp maj) x s + q*(high s*(1-wal s x))
  have pos (s : Finset J) : 0 ≤ n s := by
    rcases s.eq_empty_or_nonempty with e|e
    · subst s; simp [n,signal]
    have b : 0 ≤ 1-wal s x := sub_nonneg.mpr (le_trans (le_abs_self _) (abs_wal s x).le)
    let v := ∏ i ∈ univ.erase i₀, fourier (p i) s
    have g : 0 ≤ v + (if 2 ≤ s.card then q else 0) := by
      split
      · have t : |v| ≤ q := by
          unfold v q
          rw [Finset.abs_prod]
          exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => h.cap i s e)
        linarith only [(abs_le.mp t).1]
      next w =>
        have j := card_pos.mpr e
        obtain ⟨i,rfl⟩ := card_eq_one.mp (show s.card=1 by omega)
        simp only [v,h.one,add_zero]
        exact pq
    have r : n s = damp^s.card * coeff maj s^2 * (1-wal s x) *
        (v + (if 2 ≤ s.card then q else 0)) := by
      simp only [n,signal,coeff_noise,h.term s e,v,high]
      split <;> ring
    rw [r]
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num [damp]) _)
      (sq_nonneg _)) b) g
  let b := 2*damp * tie (Fintype.card J)^2 * q
  have e (i) (hi : i ∈ hit x) : b ≤ n {i} := by
    have d : x i ≠ 0 := (mem_filter.mp hi).2
    simp only [b,n,signal,coeff_noise,h.term _ (singleton_nonempty i),h.one,
      coeff_maj_singleton h.odd,wal_singleton,sg,ite_eq_right d,high,card_singleton,q]
    norm_num
    exact le_of_eq (by ring)
  have k := single_floor x pos e
  rw [show (∑ s, n s) = gap (∑ i,p i) (noise damp maj) x +
       q * ∑ s : Finset J, high s * (1-wal s x) by
      simp only [n,sum_add_distrib,←mul_sum,gap_eq]] at k
  have c := mul_le_mul_of_nonneg_left (tail_charge x) pq
  have t := mul_le_mul_of_nonneg_left (tie_bounds h.odd).1
    (show 0 ≤ (wt x:ℝ) * q by positivity)
  change (wt x:ℝ)*q / 16 ≤ _
  unfold b at k
  have a' := mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α:=ℝ) (Fintype.card J))
  unfold damp at c a' ⊢
  linarith only [a',t,c,show 0 ≤ (wt x:ℝ)*q by positivity]

lemma Profile.plain (h : Profile p i₀ a)
    (z : ∀ i, i ≠ i₀ → a i=1) (x : Cube J) :
    (wt x:ℝ) * (2*tie (Fintype.card J)^2) ≤ gap (∑ i,p i) maj x := by
  have w (s : Finset J) : (∏ i ∈ univ.erase i₀, fourier (p i) s) = 1 :=
    prod_eq_one fun i hi => all_one (p i) (fun j => (h.one i j).trans (z i (mem_erase.mp hi).1)) _
  rw [gap_eq]
  apply single_floor x
  · intro s
    rcases s.eq_empty_or_nonempty with e|e
    · subst s; simp [signal]
    rw [signal,h.term s e,w,mul_one,←sq]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (le_trans (le_abs_self _) (abs_wal s x).le))
  · intro i hi
    have d : x i ≠ 0 := (mem_filter.mp hi).2
    rw [signal,h.term _ (singleton_nonempty i),w,mul_one,wal_singleton,sg,ite_eq_right d,
      coeff_maj_singleton h.odd]
    exact le_of_eq (by ring)

#print axioms Profile.damped
#print axioms Profile.plain
end Dense50.Lower
