module
public import Dense50.Many
public import Dense50.Choose
/-! The two neighboring batch sizes suffice when many trials are available. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family

variable {P : LawFam G} {S : Flat G} {l δ ρ : ℝ} {j r a : ℕ}

lemma obs_trial_all (j : ℕ) (S : Flat G) (P : LawFam G) {r a : ℕ}
    (hr : 1 ≤ r) (ha : 1 ≤ a) :
    (1-1/(2:ℝ)^j)*(obs S P (2*r) - 2*obs S P r) ≤
      (obs S P (a+2*r)-2*obs S P (a+r)+obs S P a)+
        repeatCost S (batch P a) (batch P (2*r)) (2^j)/(2:ℝ)^j := by
  change 0 < r at hr
  change 0 < a at ha
  let R := batch P r
  let A := batch P a
  have e (f : Point G → ℝ) :
      (addLaw A (batch P (2*r))).avg f = (addLaw A (meet R R)).avg f := by
    rw [two_mul]
    simp only [addLaw,avg_bind,avg_map]
    exact A.avg_congr fun i _ => batch_add P hr hr _
  have k : h S (addLaw A (batch P (2*r))) = h S (addLaw A (meet R R)) := e _
  have u : repeatCost S A (batch P (2*r)) (2^j) = repeatCost S A (meet R R) (2^j) := e _
  have d : obs S P (2*r) = obs S P r + obs S P r + h S (addLaw R R) := by
    rw [two_mul]; exact obs_add S P hr hr
  rw [obs_add S P ha (show 0 < 2*r by omega),obs_add S P ha hr,d]
  unfold A R at k u
  rw [k,u]
  unfold R
  have y := many_trial3 S (batch P a) (batch P r) (show 0 < 2^j by positivity)
  push_cast at y
  unfold repeatCost
  linarith only [y]

lemma batch_convex (S : Flat G) (P : LawFam G) {r : ℕ} (hr : 0 < r) :
    2*obs S P (r+2*r) ≤ obs S P (2*r+2*r) + obs S P (2*r) := by
  have e := obs_trial_all 0 S P hr (show 0 < 2*r by omega)
  rw [show 2*r+r=r+2*r by omega] at e
  simp only [pow_zero,repeatCost,obs_one,avg_const] at e
  linarith only [e]

lemma many_curve (q : Input G) (hp : Fits P S)
    (sp : Spread S (batch P (2*r)) (((2*r:ℕ):ℝ)*l))
    (hl : 0 < l) (hr : 0 < r) (ha : 0 < a) (ha' : a ≤ 2*r)
    (hd : 0 < δ) (pr : 0 < ρ) (t0 : 1/(2:ℝ)^j ≤ δ) (w : M j ρ ≤ δ) :
    (1-δ)*(obs S P (2*r)-2*obs S P r) ≤
    (obs S P (a+2*r)-2*obs S P (a+r)+obs S P a) +
    δ*(obs S P (a+2*r)-obs S P a-obs S P (2*r)) +
    4/ρ*((2*r:ℕ):ℝ)^2*l*h S P := by
  have d : 0 ≤ obs S P (2*r) - 2*obs S P r := by
    rw [two_mul,obs_add S P hr hr,two_mul]
    linarith only [h_nonneg (fits_sum (batch_fits hp r) (batch_fits hp r))]
  have b := repeat_est q (batch_fits hp a) (batch_fits hp (2*r)) (by positivity) sp pr hd w
  have y := obs_trial_all j S P hr ha
  have m := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha' : (a:ℝ) ≤ ((2*r:ℕ):ℝ)) (h_nonneg hp)
  have z := mul_le_mul_of_nonneg_left ((batch_le hp ha).trans m)
    (show 0 ≤ 4/ρ * (((2*r:ℕ):ℝ)*l) by positivity)
  have eq := obs_add S P ha (show 0 < 2*r by omega)
  linarith only [y,b,z,mul_le_mul_of_nonneg_right t0 d,congrArg (fun x : ℝ => δ*x) eq]

lemma neighbor_score (q : Input G) (hp : Fits P S)
    (sp : Spread S (batch P (2*r)) (((2*r:ℕ):ℝ)*l))
    (hl : 0 < l) (hr : 0 < r)
    (hd : 0 < δ) (pr : 0 < ρ) (t0 : 1/(2:ℝ)^j ≤ δ) (w : M j ρ ≤ δ) :
    6*score S P l (2*r) ≤
      (1+2*δ)*score S P l (2*r+2*r)+(8-8*δ)*score S P l r +
      12/ρ*((2*r:ℕ):ℝ)^2*l*h S P := by
  have a := many_curve q hp sp hl hr hr (by omega) hd pr t0 w
  have b := many_curve q hp sp hl hr (show 0 < 2*r by omega) le_rfl hd pr t0 w
  have c := mul_le_mul_of_nonneg_left (batch_convex S P hr) hd.le
  rw [← two_mul r] at a
  rw [show 2*r+r=r+2*r by omega] at b
  unfold score
  push_cast at *
  simp only [div_eq_mul_inv] at a b ⊢
  linarith only [a,b,c]

#print axioms neighbor_score
end Dense50
