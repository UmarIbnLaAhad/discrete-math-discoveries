module
public import Dense50.BlockSignal
public import Dense50.RampExpect
/-! One bounded test working against all shifts, including the small case. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50.Lower
variable {I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] [DecidableEq D]

omit [DecidableEq J] in
lemma majBound (x : Cube J) : |maj x| ≤ 1 := by unfold maj; split <;> norm_num

def TestFor [Add J] (p : Point J) (w : J → ℝ) (N η : ℝ) :=
    ∃ g : J → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      ∀ x, 21/10*η*w x ≤ N*gap p g x

lemma ramp_floor {d b q η L w t : ℝ} (pd : 0 < d) (pb : 0 < b)
    (pe : 0 < η) (he : η ≤ 1/4) (_pq : 0 ≤ q) (pw : 0 ≤ w) (uw : w ≤ d*b)
    (lo : 2048*η ≤ √d*q) (lc : w*q/16 ≤ b*L)
    (z : 3/(160*√d)*min L (28*√d) ≤ t) :
    21/10*η*w ≤ d*b*t := by
  have r := Real.sqrt_pos_of_pos pd
  have rr := Real.sq_sqrt pd.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left z (mul_pos pd pb).le)
  rw [show d*b*(3/(160*√d)*min L (28*√d)) = (3/160*√d*b)*min L (28*√d) by
    field_simp; rw [rr]]
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 3/160*√d*b)]
  apply le_min
  · linarith only [mul_le_mul_of_nonneg_left lo pw,
      mul_le_mul_of_nonneg_left lc r.le,mul_nonneg pe.le pw]
  · have a := mul_le_mul_of_nonneg_right he pw
    linarith only [a,uw,congrArg (fun x : ℝ => x*b) rr]

variable {p : I → Point (Cube J)} {i₀ : I} {a : I → ℝ} {η : ℝ}

theorem Profile.ramp_test (h : Profile p i₀ a) (D : Type) [Fintype D] [DecidableEq D] [Nonempty D]
    (pe : 0 < η) (he : η ≤ 1/4)
    (lo : 2048*η ≤ √(Fintype.card D) * ∏ i ∈ univ.erase i₀, a i) :
    TestFor (independentBlocks D (∑ i,p i)) weightAll
       ((Fintype.card D:ℝ)*Fintype.card J) η := by
  let g : Cube J → ℝ := noise damp maj
  let P := ∑ i,p i
  let q := ∏ i ∈ univ.erase i₀,a i
  have pq : 0 ≤ q := (prod_pos fun i _ => h.pos i).le
  have pb : 0 < (Fintype.card J:ℝ) := Nat.cast_pos.mpr h.odd.pos
  have hg (x : Cube J) : |g x| ≤ 1 :=
    abs_noise_le (by norm_num [damp]) (by norm_num [damp]) majBound x
  let x : D → ℝ := fun _ => expect P g
  let M := ∑ i,x i
  refine ⟨bigTest g M,fun _ => ramp_mem _ _ (fun _ => hg _),?_⟩
  intro v
  let y : D → ℝ := fun i => expect P (fun z => g (v i + z))
  have step (i : D) : (wt (v i):ℝ)*q / 16 ≤ (Fintype.card J:ℝ)*(x i-y i) := h.damped _
  have cond : ∀ i, -1 ≤ y i ∧ y i ≤ x i ∧ x i ≤ 1 := by
    intro i
    have u : |y i| ≤ 1 := expect_mem P _ fun _ => hg _
    have t : |x i| ≤ 1 := expect_mem P g hg
    refine ⟨(abs_le.mp u).1,?_,(abs_le.mp t).2⟩
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (le_trans (by positivity) (step i)) pb)
  have w := sum_le_sum (s:=univ) (fun i _ => step i)
  rw [←sum_div,←sum_mul,←mul_sum,sum_sub_distrib] at w
  have gap' : gap (independentBlocks D P) (bigTest g M) v = ramp x M - ramp y M := by
    unfold gap bigTest
    simp only [Pi.add_apply]
    rw [ramp_expect P (fun _ : D => g),ramp_expect P (fun i t => g (v i+t))]
  rw [gap']
  exact ramp_floor (by positivity) pb pe he pq (weight_limits v).1 (weight_limits v).2 lo w
    (ramp_gap x y cond)

theorem Profile.plain_test (h : Profile p i₀ a) (D : Type) [Fintype D] [DecidableEq D] [Nonempty D]
    (he : η ≤ 1/4) (z : ∀ i, i ≠ i₀ → a i=1) :
    TestFor (independentBlocks D (∑ i,p i)) weightAll
       ((Fintype.card D:ℝ)*Fintype.card J) η := by
  let P := ∑ i,p i
  refine ⟨smallTest maj,small_range _ majBound,?_⟩
  intro v
  have k := sum_le_sum (s:=univ) fun i _ => h.plain z (v i)
  rw [← sum_mul] at k
  have g : gap (independentBlocks D P) (smallTest maj) v =
      (∑ i, gap P maj (v i)) * (1/(2*(Fintype.card D:ℝ))) := by
    have u := small_expect P maj (0 : D → Cube J)
    simp only [Pi.zero_apply,zero_add] at u
    rw [gap,u,small_expect]
    simp only [gap,sum_sub_distrib]
    ring
  rw [g,show (Fintype.card D:ℝ)*Fintype.card J*
        ((∑ i, gap P maj (v i)) * (1/(2*(Fintype.card D:ℝ)))) =
      (Fintype.card J:ℝ) * (∑ i, gap P maj (v i))/2 by field_simp]
  change weightAll v * (2*tie (Fintype.card J)^2) ≤ ∑ i, gap P maj (v i) at k
  have w := (weight_limits v).1
  linarith only [mul_le_mul_of_nonneg_right he w,mul_le_mul_of_nonneg_right (tie_bounds h.odd).1 w,
    mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α:=ℝ) (Fintype.card J)),w]

#print axioms Profile.ramp_test
#print axioms Profile.plain_test
end Dense50.Lower
