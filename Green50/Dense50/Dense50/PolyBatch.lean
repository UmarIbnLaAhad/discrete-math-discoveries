module
public import Dense50.Neighbor
public import Dense50.AdjacentPower
/-! Cancel the penalty at both adjacent scales. This gives a smoothing
constant polynomial in the inverse gap from exponent one. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

lemma step_bound {i j : ℕ} {ρ l δ : ℝ}
    (hl : 0 < l) (hd : 0 < δ) (du : δ < 1/10) (pr : 0 < ρ)
    (t0 : 1/(2:ℝ)^j ≤ δ) (w : M j ρ ≤ δ)
    {P : LawFam G} {S : Flat G} (q : Input G) (hp : Fits P S)
    (ph : 0 < h S P)
    (sp : Spread S (batch P (2^(i+1))) (((↑(2^(i+1):ℕ)):ℝ)*l)) :
    score S P l (2^(i+1)) / ((2:ℝ)^(i+1)*h S P) ≤
      (1+2*δ)/3 * B (i+2) l + 2*(1-δ)/3 * B i l + 2/ρ * (2:ℝ)^(i+1) * l := by
  rw [pow_succ' (2:ℕ) i] at sp
  have g := neighbor_score q hp sp hl (by positivity) hd pr t0 w
  rw [← two_mul (2*2^i:ℕ),← pow_succ' (2:ℕ) i,← pow_succ' (2:ℕ) (i+1)] at g
  have a := (div_le_iff₀ (by positivity)).mp (score_ratio q hp ph i l)
  have b := (div_le_iff₀ (by positivity)).mp (score_ratio q hp ph (i+2) l)
  apply (div_le_iff₀ (by positivity)).mpr
  have x := mul_le_mul_of_nonneg_left a (show 0 ≤ 8-8*δ by linarith)
  have y := mul_le_mul_of_nonneg_left b (show 0 ≤ 1+2*δ by positivity)
  push_cast at g
  simp only [div_eq_mul_inv] at g ⊢
  simp only [pow_succ (2:ℝ)] at g x y ⊢
  linarith only [x,y,g]

lemma B_step {i j : ℕ} {ρ l δ : ℝ}
    (hl : 0 < l) (hd : 0 < δ) (du : δ < 1/10) (pr : 0 < ρ)
    (t0 : 1/(2:ℝ)^j ≤ δ) (w : M j ρ ≤ δ) :
    B (i+1) l ≤ (1+2*δ)/3 * B (i+2) l + 2*(1-δ)/3 * B i l +
      2/ρ * (2:ℝ)^(i+1)*l := by
  have z : 0 ≤ (1+2*δ)/3 * B (i+2) l + 2*(1-δ)/3 * B i l +
      2/ρ * (2:ℝ)^(i+1)*l := by
    have k := B_nonneg (i+2) l
    have h := B_nonneg i l
    have f : 0 < 1-δ := by linarith
    positivity
  refine csSup_le (scores_ne _ _) ?_
  rintro x (rfl|⟨E,_,_,_,_,q,S,P,hp,p,rfl⟩)
  · exact z
  rcases le_or_gt (score S P l (2^(i+1))) 0 with a|a
  · exact (div_nonpos_of_nonpos_of_nonneg a (by positivity)).trans z
  obtain ⟨U,_,dh,db,v⟩ := score_cut hp l (2^(i+1))
  have f := fits_cut P U
  have pk : 0 < h U (cut P U) := by
    have g := (a.trans_le db).trans_le (score_le f l _)
    exact pos_of_mul_pos_right g (by positivity)
  have k := step_bound hl hd du pr t0 w q f pk v
  refine le_trans ?_ k
  exact div_le_div₀ (a.trans_le db).le db (by positivity)
     (mul_le_mul_of_nonneg_left dh (by positivity))

theorem neighbor_recurrence {γ : ℝ} (g : 0 < γ) (u : γ < 1) :
    ∃ A : ℝ, 0 < A ∧ AdjacentRecurrence B A (1+γ⁻¹) := by
  obtain ⟨A,p,f⟩ := choose_batch g u
  refine ⟨A,p,?_⟩
  intro δ hd du n hn l hl
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  subst n
  obtain ⟨i,ρ,pr,t0,w,c⟩ := f δ hd du
  exact (B_step hl hd du pr t0 w).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right c (by positivity)) hl.le))

theorem batch_polynomial {p : ℝ} (hp : 3 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u → u < 1/2 →
      ∀ l : ℝ, 0 < l → ∀ j : ℕ, M j l ≤ C/u^p*((2:ℝ)^j*l)^(1-u) := by
  let γ := (p-2)⁻¹
  have g : 0 < γ := inv_pos.mpr (by linarith)
  have b : γ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨A,hA,r⟩ := neighbor_recurrence g b
  have e : 1+(1+γ⁻¹) = p := by simp [γ]; ring
  refine ⟨1+32*A*(100:ℝ)^(1+γ⁻¹),by positivity,?_⟩
  intro u hu hu' l hl j
  have a := adjacent_explicit hA (show 0 < 1+γ⁻¹ by positivity)
    (fun l _ => B_zero l) (fun i l _ => B_cap i l) r hu hu' hl j
  rw [e] at a
  exact (M_le_B j l).trans a

#print axioms batch_polynomial
end Dense50
