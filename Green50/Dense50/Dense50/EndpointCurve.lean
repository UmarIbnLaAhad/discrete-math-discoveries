module
public import Dense50.EndpointScale
public import Dense50.FreshMany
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

lemma obs_fresh (j : ℕ) (S : Flat G) (P : LawFam G) {r a : ℕ}
    (hr : 1 ≤ r) (ha : 1 ≤ a) :
    (1-1/(2:ℝ)^j)*(obs S P (2*r) - 2*obs S P r) ≤
      (obs S P (a+2*r)-2*obs S P (a+r)+obs S P a)+
        fixedCost S (batch P a) (batch P (2*r)) (2^j)/(2:ℝ)^j := by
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
  have u : fixedCost S A (batch P (2*r)) (2^j) = fixedCost S A (meet R R) (2^j) := by
    rw [two_mul]
    exact batch_add P hr hr _
  have d : obs S P (2*r) = obs S P r + obs S P r + h S (addLaw R R) := by
    rw [two_mul]; exact obs_add S P hr hr
  rw [obs_add S P ha (show 0 < 2*r by omega),obs_add S P ha hr,d]
  unfold A R at k u
  rw [k,u]
  unfold R
  have y := fresh_many_trial3 S (batch P a) (batch P r) (show 0 < 2^j by positivity)
  push_cast at y
  unfold fixedCost
  linarith only [y]

lemma endpoint_curve (q : Input G) (hp : Fits P S)
    (sp : Spread S (batch P a) l)
    (hr : 0 < r) (ha : 0 < a) (t0 : 1/(2:ℝ)^j ≤ δ) (w : M j l ≤ δ) :
    (1-δ)*(obs S P (2*r)-2*obs S P r) ≤
    (obs S P (a+2*r)-2*obs S P (a+r)+obs S P a) +
    δ*(obs S P (a+2*r)-obs S P a-obs S P (2*r)) := by
  have d : 0 ≤ obs S P (2*r) - 2*obs S P r := by
    rw [two_mul,obs_add S P hr hr,two_mul]
    linarith only [h_nonneg (fits_sum (batch_fits hp r) (batch_fits hp r))]
  have b := fixed_est q (batch_fits hp a) (batch_fits hp (2*r)) sp w
  have y := obs_fresh j S P hr ha
  have eq := obs_add S P ha (show 0 < 2*r by omega)
  linarith only [y,b,mul_le_mul_of_nonneg_right t0 d,congrArg (fun x : ℝ => δ*x) eq]

lemma endpoint_score (q : Input G) (hp : Fits P S)
    (sp : Spread S (batch P (2*r)) (((2*r:ℕ):ℝ)*l))
    (hr : 0 < r) (t0 : 1/(2:ℝ)^j ≤ δ) (w : M j (((2*r:ℕ):ℝ)*l) ≤ δ) :
    6*score S P l (2*r) ≤
      (1+2*δ)*score S P l (2*r+2*r)+(8-8*δ)*score S P l r := by
  have hd : 0 ≤ δ := le_trans (by positivity) t0
  have a := endpoint_curve q hp (half_spread hr sp) hr hr t0 w
  have b := endpoint_curve q hp sp hr (show 0 < 2*r by omega) t0 w
  have c := mul_le_mul_of_nonneg_left (batch_convex S P hr) hd
  rw [← two_mul r] at a
  rw [show 2*r+r=r+2*r by omega] at b
  unfold score
  push_cast at *
  linarith only [a,b,c]

#print axioms endpoint_score
end Dense50
