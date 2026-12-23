module
public import Dense50.Penalty
/-! A mixed-law estimate for the repeated labels in an arbitrary power-of-two
trial. Unlike the single-scale comparison, this uses a bound on all batches. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family

def repeatCost (S : Flat G) (P Q : LawFam G) (t : ℕ) :=
  (addLaw P Q).avg (fun k => obs S (Family.pure k) t)

variable {P Q : LawFam G} {S : Flat G} {ρ δ l : ℝ} {j : ℕ}

theorem small_batch (q : Input G) (hp : Fits P S) (sp : Spread S P ρ)
    (e : M j ρ ≤ δ) : obs S P (2^j) ≤ δ*(2:ℝ)^j*h S P := by
  rcases (h_nonneg hp).eq_or_lt with z|p
  · refine (obs_upper hp).trans ?_
    rw [←z,mul_zero,mul_zero]
  have m := (ratio_le q hp sp p j).trans e
  rwa [div_le_iff₀ (by positivity),← mul_assoc] at m

theorem point_batch (q : Input G) (hδ : 0 < δ) (e : M j ρ ≤ δ)
    (k : Point G) (u : k.within S) :
    ∃ T, T ≤ S ∧
       (obs S (Family.pure k) (2^j) - δ*(2:ℝ)^j*loss S k)/(2*(2:ℝ)^j) ≤
        profile S (Family.pure k) T - ρ/2*tax S T := by
  let K := Family.pure k
  have hp : Fits K S := pure_fit u
  obtain ⟨T,ht,eq,ma⟩ := excess_peak S K ρ
  have a := excess_nonneg hp ρ
  have sp : Spread T (cut K T) ρ := by
    intro U hu
    have b := ma U (hu.trans ht)
    rw [profile_cut _ S hu]
    rw [tax_add S T U] at b
    linarith only [b,eq]
  have b := small_batch q (fits_cut K T) sp e
  have d : h T (cut K T) ≤ loss S k := by
    rw [h_cut _ S]
    exact (sub_le_self _ (profile_nonneg hp ht)).trans_eq (avg_pure _ _)
  have g := b.trans (mul_le_mul_of_nonneg_left d (by positivity))
  rw [batch_obs_cut] at g
  push_cast at g
  refine ⟨T,ht,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have p := profile_nonneg (batch_fits hp (2^j)) ht
  have f : 0 ≤ profile S K T - ρ*tax S T := a.trans eq.ge
  change obs S K (2^j) - δ*(2:ℝ)^j*loss S k ≤ (profile S K T - _)*_
  linarith only [g,p,mul_nonneg (by positivity : 0 ≤ (2:ℝ)^j) f]

private lemma avg_right_aux {A : Type} (P : Family A) (c : ℝ) (f : A → ℝ) :
    (P.avg fun a => f a * c) = P.avg f * c := by
  simp only [avg,sum_mul,mul_assoc]

theorem repeat_est (q : Input G) (hp : Fits P S) (hq : Fits Q S)
    (hl : 0 ≤ l) (sp : Spread S Q l)
    (hρ : 0 < ρ) (hδ : 0 < δ) (e : M j ρ ≤ δ) :
    repeatCost S P Q (2^j) / (2:ℝ)^j ≤
     δ*h S (addLaw P Q)+4/ρ*l*h S P := by
  have f := fresh hp hq hl sp (half_pos hρ)
    (fun k => (obs S (Family.pure k) (2^j) - δ*(2:ℝ)^j*loss S k)/(2*(2:ℝ)^j))
    (point_batch q hδ e)
  simp only [div_eq_mul_inv,avg_right_aux,avg_sub,avg_mul] at f
  change (repeatCost S P Q (2^j) - δ*(2:ℝ)^j*h S (addLaw P Q)) * (2*(2:ℝ)^j)⁻¹ ≤
    l * (ρ * 2⁻¹)⁻¹ * h S P at f
  rw [←div_eq_mul_inv,div_le_iff₀ (by positivity)] at f
  rw [div_le_iff₀ (by positivity)]
  rw [show l * (ρ * 2⁻¹)⁻¹ = (4/ρ*l)/2 by ring] at f
  linarith only [f]

#print axioms repeat_est
end Dense50
