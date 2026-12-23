module
public import Dense50.Ratio

/-! An asymmetric convolution estimate by adjoining a branch label. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family
variable {S : Flat G} {P R : LawFam G} {w l D B β : ℝ}

def coin (w : ℝ) (a : 0 < w) (b : w ≤ 1) : Family Bool :=
  ⟨Bool, fun i => if i then w/2 else 1-w/2, by
    constructor
    · intro i
      cases i <;> simp <;> linarith
    · simp, id⟩

def mix (P R : LawFam G) (a : 0 < w) (b : w ≤ 1) :=
  (coin w a b).bind fun i => if i then P else R

omit [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G] in
lemma avg_mix (P R : LawFam G) (a : 0 < w) (b : w ≤ 1) (f : Point G → ℝ) :
    (mix P R a b).avg f = w/2*P.avg f + (1-w/2)*R.avg f := by
  rw [mix,avg_bind]
  change (∑ i : Bool, (if i then w/2 else 1-w/2)*(if i then P else R).avg f) = _
  simp

omit [DecidableEq G] in
lemma fits_mix (hp : Fits P S) (hr : Fits R S) (a : 0 < w) (b : w ≤ 1) :
    Fits (mix P R a b) S := by
  apply Family.on_bind
  intro i _
  split
  · exact hp
  · exact hr

omit [DecidableEq G] in
lemma mix_le (hp : Fits P S) (hr : Fits R S) (a : 0 < w) (b : w ≤ 1) :
    h S (mix P R a b) ≤ w*h S P + h S R := by
  have e : h S (mix P R a b) = w/2*h S P + (1-w/2)*h S R := avg_mix _ _ _ _ _
  rw [e]
  linarith only [mul_nonneg a.le (h_nonneg hp),mul_nonneg a.le (h_nonneg hr)]

omit [DecidableEq G] in
lemma spread_mix (hp : Fits P S) (hr : Fits R S) (a : 0 < w) (b : w ≤ 1)
    (sp : Spread S P l) (sr : Spread S R (D*(w*l))) :
    Spread S (mix P R a b) ((D+1)*(w*l)) := by
  intro T ht
  have e : profile S (mix P R a b) T =
      w/2*profile S P T + (1-w/2)*profile S R T := by
    simp only [profile,avg_mix]
    ring
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left (sp T ht) a.le,sr T ht,
    mul_nonneg a.le (profile_nonneg hp ht),mul_nonneg a.le (profile_nonneg hr ht)]

lemma mix_ge (hp : Fits P S) (hr : Fits R S) (a : 0 < w) (b : w ≤ 1) :
    w/4 * h S (addLaw R P) ≤ h S (addLaw (mix P R a b) (mix P R a b)) := by
  have e : h S (addLaw (mix P R a b) (mix P R a b)) =
      w/2 * h S (addLaw P (mix P R a b)) +
      (1-w/2) * (w/2*h S (addLaw R P)+(1-w/2)*h S (addLaw R R)) := by
    simp only [h,addLaw,avg_bind,avg_map,avg_mix,avg_add,avg_mul]
    ring
  rw [e]
  have c : 1/2 ≤ 1-w/2 := by linarith
  have d : 0 ≤ 1-w/2 := by linarith
  have j := h_nonneg (fits_sum hr hp)
  have k := h_nonneg (fits_sum hr hr)
  have g := h_nonneg (fits_sum hp (fits_mix hp hr a b))
  calc
    _ = 1/2*(w/2*h S (addLaw R P)) := by ring
    _ ≤ (1-w/2)*(w/2*h S (addLaw R P)) := mul_le_mul_of_nonneg_right c (by positivity)
    _ ≤ _ := le_add_of_nonneg_of_le (by positivity)
       (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) d)

theorem asymm (q : Input G) (hp : Fits P S) (hr : Fits R S) (a : 0 < w)
    (b : w ≤ 1) (hl : 0 < l) (hD : 0 < D) (hB : 0 < B)
    (step : ∀ t : ℝ, 0 < t → WeakAll t (B*t^β))
    (sp : Spread S P l) (sr : Spread S R (D*(w*l))) (j : h S R ≤ D*w*h S P) :
    h S (addLaw R P) ≤ (4*B*(D+1)^β*(D+1))*(w*l)^β*h S P := by
  have k := step _ (show 0 < (D+1)*(w*l) by positivity) G q S _
    (fits_mix hp hr a b) (spread_mix hp hr a b sp sr)
  have e : h S (mix P R a b) ≤ (D+1)*w*h S P := by
    linarith only [mix_le hp hr a b,j]
  have g := (mix_ge hp hr a b).trans
    (k.trans (mul_le_mul_of_nonneg_left e (by positivity)))
  rw [Real.mul_rpow (show 0 ≤ D+1 by positivity) (by positivity)] at g
  apply le_of_mul_le_mul_left _ a
  linarith only [g]

#print axioms asymm
end Dense50
