module
public import Dense50.Weak
public import Dense50.CurvResults
/-! Apply the weak estimate at a fixed scale before pairing two
copies with the same labels. Convert the resulting three-trial
estimate to the second difference of the batch profile. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family

variable {S : Flat G} {ε ρ l C : ℝ} {P Q : LawFam G}

theorem cut_same (w : Weak G ρ (ε/2)) (he : 0 < ε) (p : Point G)
    (u : p.within S) :
    ∃ T, T ≤ S ∧ loss S (p.plus p) - ε*loss S p ≤
         profile S (Family.pure p) T - (ρ*(ε/2))*tax S T := by
  let R := Family.pure p
  have f := pure_fit u
  obtain ⟨T,ht,b,v⟩ := regular f ρ
  have a := w T _ (fits_cut _ _) v
  rw [h_cut _ S] at a
  have k := h_cut_sum S T R R
  have m := profile_sum_le S T R R
  have d : h S (addLaw R R) = loss S (p.plus p) := by
    simp only [R,h,addLaw,avg_bind,avg_map,avg_pure]
  have c : h S R = loss S p := avg_pure _ _
  rw [d] at k
  change ρ * tax S T ≤ h S R at b
  rw [c] at b
  change h T _ ≤ ε/2 * (h S R - _) at a
  rw [c] at a
  refine ⟨T,ht,?_⟩
  have n : 0 ≤ profile S R T := profile_nonneg f ht
  change loss S (p.plus p) - ε*loss S p ≤ profile S R T - _
  change h T (addLaw (cut R T) (cut R T)) ≤ ε / 2 * (loss S p - profile S R T) at a
  linarith only [k,m,a,mul_le_mul_of_nonneg_left b he.le,mul_nonneg he.le n]

def Mixed (ε C : ℝ) :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G],
    Input G → ∀ (S : Flat G) (P Q : LawFam G) (l : ℝ),
    Fits P S → Fits Q S → 0 ≤ l → Spread S Q l →
    sameLoss S P Q ≤ ε * h S (addLaw P Q) + C*l*h S P

theorem mixed_all (he : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ Mixed ε C := by
  obtain ⟨ρ,hρ,b⟩ := weak_all (half_pos he)
  refine ⟨1/(ρ*(ε/2)),by positivity,?_⟩
  intro G _ _ _ _ a S P Q l hp hq hl sp
  have step := fresh hp hq hl sp (show 0 < ρ*(ε/2) by positivity)
    (fun p => loss S (p.plus p) - ε*loss S p) (cut_same (b G a) he)
  rw [avg_sub,avg_mul] at step
  change sameLoss S P Q - ε*h S (addLaw P Q) ≤ _ at step
  rw [show 1/(ρ*(ε/2))*l = l/(ρ*(ε/2)) by ring]
  linarith only [step]

lemma observation_trial (S : Flat G) (P : LawFam G) {r a : ℕ}
    (hr : 1 ≤ r) (ha : 1 ≤ a) :
    obs S P (2*r) - 2*obs S P r ≤
      2*(obs S P (a+2*r)-2*obs S P (a+r)+obs S P a)+
        sameLoss S (batch P a) (batch P (2*r)) := by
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
  have u : sameLoss S A (batch P (2*r)) = sameLoss S A (meet R R) := e _
  have d : obs S P (2*r) = obs S P r + obs S P r + h S (addLaw R R) := by
    rw [two_mul]; exact obs_add S P hr hr
  rw [obs_add S P ha (show 0 < 2*r by omega),obs_add S P ha hr,d]
  unfold A R at k u
  rw [k,u]
  unfold R
  linarith only [trial3 S (batch P a) (batch P r)]

theorem curve (q : Input G) {r N : ℕ} (hr : 1 ≤ r) (hc : 0 ≤ C)
    (hm : Mixed (1/(N:ℝ)^2) C) (hl : 0 ≤ l)
    (hp : Fits P S) (sp : Spread S (batch P (2*r)) (3*(2*r:ℕ)*l)) :
    CurvatureEstimate (obs S P) r N l (h S P) C := by
  intro a ha
  refine ⟨_,observation_trial S P hr ha,?_⟩
  have v := hm G q S _ _ _ (batch_fits hp a) (batch_fits hp (2*r)) (by positivity) sp
  rw [obs_add S P (show 0 < a from ha) (show 0 < 2*r by omega)]
  refine v.trans ?_
  linarith only [mul_le_mul_of_nonneg_left (batch_le hp ha)
    (show 0 ≤ C*(3*(2*r:ℕ)*l) by positivity)]

#print axioms curve
end Dense50
