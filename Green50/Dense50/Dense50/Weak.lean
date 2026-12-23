module
public import Dense50.Fresh
public import Dense50.TrialLifts
import Mathlib.Analysis.SpecificLimits.Basic

/-! A first, non-sharp contraction, sufficient for the batch argument.
The premise 'Input' is discharged with the entropic Marton theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family

def Input (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G] :=
  ∀ (S : Flat G) (p : Point G), p.within S → ∃ T, T ≤ S ∧
    (3/4) * loss S p - 24*(loss S p - loss S (p.plus p)) ≤
      profile S (Family.pure p) T - (1/52)*tax S T

def Weak (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]
    (l c : ℝ) :=
  ∀ (S : Flat G) (P : LawFam G), Fits P S → Spread S P l →
    h S (addLaw P P) ≤ c * h S P

lemma same_le (S : Flat G) (P Q : LawFam G) :
    sameLoss S P Q ≤ h S (addLaw P Q) :=
  Family.avg_le _ fun _ _ => sub_le_sub_left (Point.ent_plus _ _) _

lemma approx (a : Input G) {P : LawFam G} {S : Flat G} {l : ℝ}
    (u : Fits P S) (hl : 0 ≤ l) (sp : Spread S (meet P P) (3*l)) :
    579 * h S (addLaw P P) ≤
    1248*l*h S P + 288*(h S (addLaw (meet P P) (meet P P))
       + h S (addLaw (addLaw P P) (addLaw P P))) := by
  let Q := meet P P
  let R := addLaw P P
  have v : Fits Q S := fits_meet u
  have k := fresh v v (show 0 ≤ 3*l by positivity) sp (by norm_num : (0:ℝ)<1/52)
    (fun p => (3/4)*loss S p - 24*(loss S p - loss S (p.plus p))) (a S)
  rw [avg_sub,avg_mul,avg_mul,avg_sub] at k
  change 3/4*h S (addLaw Q Q)-24*(h S (addLaw Q Q)-sameLoss S Q Q) ≤
    3*l/(1/52)*h S Q at k
  have b : h S Q ≤ 2*h S P := by
    unfold Q
    rw [ent_meet]
    linarith only [h_nonneg (fits_sum u u)]
  have m := trial4 S P
  have i : h S R ≤ h S (addLaw Q Q) := by
    unfold Q R
    linarith only [m,h_sum_left S (addLaw P P) (addLaw P P),same_le S (meet P P) (meet P P)]
  unfold Q R at i
  unfold Q at k b
  linarith only [m,k,i,mul_le_mul_of_nonneg_left b hl]

theorem improve (a : Input G) {l c : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ c)
    (b : Weak G (6*l) c) : Weak G l ((192*c+832*l)/193) := by
  intro S P u sp
  obtain ⟨U,_,le,good,w1,w2⟩ := common u sp 2 (by decide)
  let K := cut P U
  have f : Fits K U := fits_cut _ _
  have w : Spread U K (6*l) := w1.weaken (by linarith)
  have wr : Spread U (addLaw K K) (6*l) := fun T ht =>
    (profile_sum_le U T K K).trans (w T ht)
  have wq : Spread U (meet K K) (6*l) := by
    change Spread U (batch (cut P U) 2) (6*l)
    convert w2 using 1
    push_cast
    ring
  have x := b U (meet K K) (fits_meet f) wq
  have y := b U (addLaw K K) (fits_sum f f) wr
  have z := approx a f (show 0 ≤ 2*l by positivity)
    (show Spread U (meet K K) (3*(2*l)) by rwa [show 3*(2*l)=6*l by ring])
  rw [ent_meet] at x
  rw [obs_two,obs_two] at good
  change h S (addLaw P P) ≤ h U (addLaw K K) at good
  change h U K ≤ h S P at le
  linarith only [x,y,z,good,mul_le_mul_of_nonneg_left le hl,mul_le_mul_of_nonneg_left le hc]

def WeakAll (l c : ℝ) :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G],
    Input G → Weak G l c

theorem small (n : ℕ) :
    ∃ l : ℝ, 0 < l ∧ WeakAll l ((385/386:ℝ)^n) := by
  induction n with
  | zero =>
    refine ⟨1, by norm_num, ?_⟩
    intro G _ _ _ _ a S P u sp
    simpa using h_sum_left S P P
  | succ n ih =>
    obtain ⟨l,hl,k⟩ := ih
    let c := (385/386:ℝ)^n
    have pc : 0 < c := by unfold c; positivity
    let t := min (l/6) (c/1664)
    have pt : 0 < t := lt_min (by positivity) (by positivity)
    have t1 : t ≤ l/6 := min_le_left _ _
    have t2 : t ≤ c/1664 := min_le_right _ _
    refine ⟨t,pt,?_⟩
    intro G _ _ _ _ a S P u sp
    have b : Weak G (6*t) c := fun U R v sr => k G a U R v (sr.weaken (by linarith))
    refine (improve a pt.le pc.le b S P u sp).trans (mul_le_mul_of_nonneg_right ?_ (h_nonneg u))
    rw [pow_succ]
    change (192*c+832*t)/193 ≤ c*(385/386)
    linarith only [t2]

theorem weak_all {ε : ℝ} (he : 0 < ε) : ∃ l : ℝ, 0 < l ∧ WeakAll l ε := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (by norm_num : (385/386:ℝ) < 1)
  obtain ⟨l,hl,k⟩ := small n
  refine ⟨l,hl,?_⟩
  intro G _ _ _ _ a S P u sp
  exact (k G a _ _ u sp).trans (mul_le_mul_of_nonneg_right hn.le (h_nonneg u))

#print axioms weak_all
end Dense50
