module
public import Dense50.Neighbor
import Mathlib.Tactic.FieldSimp
/-! Posterior refinement, a bound with a fixed second law and fresh
first labels, and the selection of a dyadic number of trials. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family

lemma more_proj (p q : Point G) (T : Flat G) :
    (p.sides q).avg (fun r => (r.proj T).ent) ≤ (p.proj T).ent := by
  have e : mixture (p.plus q).p (fun t => (p.side q t).p) = p.p := by
    funext x
    simp only [mixture,Point.side_weight,← mul_sum,Point.sum_flip q.p,q.law.2,mul_one]
  have a := H_mixture (p.plus q).law fun t => ((p.side q t).proj T).law
  unfold Point.proj Point.image at a
  simp only [←push_mixture,e] at a
  exact a

lemma profile_refine (S T : Flat G) (P Q : LawFam G) :
    profile S P T ≤ profile S (meet P Q) T := by
  unfold profile
  apply sub_le_sub_left
  rw [meet,avg_bind]
  apply P.avg_le
  intro i _
  rw [avg_bind]
  exact (Q.avg_le (g:=fun _ => ((P.val i).proj T).ent)
        (fun j _ => more_proj _ _ _)).trans_eq (avg_const _ _)

variable {P Q : LawFam G} {S : Flat G} {l δ : ℝ} {j r : ℕ}

lemma half_spread (hr : 0 < r) (sp : Spread S (batch P (2*r)) l) :
    Spread S (batch P r) l := by
  intro T ht
  have a := sp T ht
  rw [two_mul,profile,batch_add P hr hr] at a
  exact (profile_refine S T _ (batch P r)).trans a

def fixedCost (S : Flat G) (P Q : LawFam G) (t : ℕ) :=
  Q.avg (fun k => obs S (addLaw P (Family.pure k)) t)

lemma fixed_est (q : Input G) (hp : Fits P S) (hq : Fits Q S)
    (sp : Spread S P l) (w : M j l ≤ δ) :
    fixedCost S P Q (2^j) / (2:ℝ)^j ≤ δ*h S (addLaw P Q) := by
  have a : fixedCost S P Q (2^j) ≤
      Q.avg (fun k => δ*(2:ℝ)^j * h S (addLaw P (Family.pure k))) := by
    apply Q.avg_le
    intro i hi
    exact small_batch q (fits_sum hp (pure_fit (hq i hi)))
      (fun T ht => (profile_sum_le S T _ _).trans (sp T ht)) w
  rw [avg_mul] at a
  have e : (Q.avg fun k => h S (addLaw P (Family.pure k))) = h S (addLaw P Q) := by
    simp only [h,addLaw,avg_bind,avg_map,avg_pure]
    exact (exchange P Q (fun p k => loss S (p.plus k))).symm
  rw [e] at a
  rw [div_le_iff₀ (by positivity)]
  linarith only [a]

theorem scale_trial :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x : ℝ, 0 < x → K*x^(1/3:ℝ) ≤ 1/10 →
      ∃ j : ℕ, 1/(2:ℝ)^j ≤ K*x^(1/3:ℝ) ∧ M j x ≤ K*x^(1/3:ℝ) := by
  obtain ⟨C,c,m⟩ := curv_power M_zero M_cap (recurrence_of_witnesses M_nonneg M_witness)
    (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have hc : 0 < C := by linarith
  refine ⟨C+2,by linarith,?_⟩
  intro x px b
  let z := x^(1/3:ℝ)
  have pz : 0 < z := rpow_pos_of_pos px _
  have a : z ≤ 1 := by
    change (C+2)*z ≤ 1/10 at b
    linarith only [b,mul_pos hc pz]
  obtain ⟨j,lo,hi⟩ := exists_nat_pow_near
    (show 1 ≤ 1/z from (le_div_iff₀ pz).mpr (by linarith)) (by norm_num : (1:ℝ)<2)
  refine ⟨j,?_,(m j x px).trans ?_⟩
  · rw [pow_succ,div_lt_iff₀ pz] at hi
    rw [div_le_iff₀ (by positivity)]
    change 1 ≤ (C+2)*z*2^j
    linarith only [hi,mul_pos (mul_pos hc pz) (by positivity : 0<(2:ℝ)^j)]
  · have t : z^3 = x := by
      unfold z
      rw [← rpow_natCast,← rpow_mul px.le]
      norm_num
    have u : (2:ℝ)^j * x ≤ z^(2:ℕ) := by
      refine (mul_le_mul_of_nonneg_right lo px.le).trans_eq ?_
      rw [← t]
      field_simp
    have e : (z^(2:ℕ))^(1/2:ℝ) = z := by
      rw [← rpow_natCast,← rpow_mul pz.le]
      norm_num
    have g := (rpow_le_rpow (by positivity) u (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq e
    exact mul_le_mul (by linarith) g (by positivity) (by positivity)

#print axioms half_spread
#print axioms fixed_est
#print axioms scale_trial
end Dense50
