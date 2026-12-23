module
public import Dense50.PolyBatch
public import Dense50.Powers
import Mathlib.Tactic.FieldSimp
/-! One choice of contraction exponent and spread works simultaneously
at all the intermediate convolution powers. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

theorem polynomial_contraction {p : ℝ} (hp : 3 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u → u < 1/2 →
      ∀ l : ℝ, 0 < l → WeakAll l ((C/u^p)*l^(1-u)) := by
  obtain ⟨C,hC,b⟩ := batch_polynomial hp
  refine ⟨4*C,by positivity,?_⟩
  intro u hu hu' l hl G _ _ _ _ q S P f sp
  rcases (h_nonneg f).eq_or_lt with e|a
  · refine (h_sum_left S P P).trans ?_
    rw [← e,mul_zero]
  have h := (ratio_le q f sp a 1).trans (b u hu hu' l hl 1)
  rw [pow_one,pow_one,obs_two,mul_rpow (by norm_num : (0:ℝ) ≤ 2) hl.le] at h
  have e : (2:ℝ)^(1-u) ≤ 2 :=
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 1-u ≤ 1 by linarith)).trans_eq (rpow_one _)
  have k := mul_le_mul_of_nonneg_left e (show 0 ≤ C/u^p * l^(1-u)*Dense50.h S P by positivity)
  simp only [div_eq_mul_inv] at k ⊢
  have g := (div_le_iff₀ (by positivity)).mp h
  simp only [div_eq_mul_inv] at g
  linarith only [g,k]

variable {p C D u y w l : ℝ}

theorem local_gain (hp : 0 < p) (hc : 0 < C) (hd : 1 ≤ D)
    (hy : 1 ≤ y) (hu : 0 < u)
    (eq : u*(3+log D+log y)=1)
    (scale : 16*C*exp (p+2) ≤ D)
    {b : ℝ} (hb : y⁻¹ ≤ b) :
    16*(C/u^p)*(b*u^p/D)^(1-u) ≤ b := by
  have py : 0 < y := by linarith
  have pd : 0 < D := by linarith
  have pb : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hh := log_le_log (by positivity) hb
  rw [log_inv] at hh
  have f := log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [log_inv] at f
  have d : -u * log u ≤ 1 := by
    have i := mul_le_mul_of_nonneg_left f hu.le
    rw [mul_sub,mul_inv_cancel₀ hu.ne'] at i
    linarith
  have e : (b*u^p/D)^(-u) ≤ exp (p+2) := by
    rw [Real.rpow_def_of_pos (by positivity),Real.exp_le_exp,
      log_div (by positivity) pd.ne',log_mul pb.ne' (by positivity),log_rpow hu]
    linarith only [mul_le_mul_of_nonneg_left d hp.le,eq,
      mul_le_mul_of_nonneg_left hh hu.le,hu]
  rw [sub_eq_add_neg,rpow_add (by positivity),rpow_one]
  calc
    _ ≤ 16*(C/u^p)*(b*u^p/D*exp (p+2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (by positivity)) (by positivity)
    _ = b*(16*C*exp (p+2)/D) := by field_simp
    _ ≤ b := mul_le_of_le_one_right pb.le ((div_le_one pd).mpr scale)

def UniformSteps (l w : ℝ) (j : ℕ) :=
  ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module (ZMod 2) E],
    ∀ (S : Flat E) (P : LawFam E), Fits P S → Spread S P l →
      h S (foldLaw P j) ≤ w^j*h S P

theorem steps (q : AllInput) (pw : 0 < w) (uw : w ≤ 1) (pl : 0 < l)
    {β F : ℝ} (pf : 0 < F) (bb : β ≤ 1)
    (weak : ∀ t : ℝ, 0 < t → WeakAll t (F*t^β))
    (j : ℕ) (gain : ∀ i : ℕ, i < j → 16*F*(w^i*l)^β ≤ w^(i+1)) :
    UniformSteps l w j := by
  induction j with
  | zero =>
    intro E _ _ _ _ S P hp sp
    simp [foldLaw]
  | succ j ih =>
    have b := ih (fun i h => gain i (by omega))
    intro E _ _ _ _ S P hp sp
    have r : Spread S (foldLaw P j) (1*(w^j*l)) := by
      intro T ht
      have a := b (E ⧸ T) _ _ (fits_push hp ht) (spread_push sp ht)
      rw [←push_fold,h_push _ ht,h_push _ ht] at a
      exact a.trans (by
        rw [one_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_left (sp T ht) (by positivity))
    have c := b E S P hp sp
    have a := asymm (q E) hp (fits_fold hp j) (show 0<w^j by positivity)
      (pow_le_one₀ pw.le uw) pl (by norm_num : (0:ℝ)<1) pf weak sp r (by rwa [one_mul])
    have t : (1+1:ℝ)^β ≤ 2 :=
      (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤1+1) bb).trans_eq (by norm_num)
    refine a.trans (mul_le_mul_of_nonneg_right ?_ (h_nonneg hp))
    refine le_trans ?_ (gain j (by omega))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left t pf.le]

#print axioms polynomial_contraction
#print axioms steps
end Dense50
