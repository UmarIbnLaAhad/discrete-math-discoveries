module
public import Dense50.EndpointCurve
public import Dense50.FinalGrowth
/-! Exact contraction of the mean deficiency from the sharp recurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

lemma exact_ratio {i j : ℕ} {l δ : ℝ}
    (hd : 0 < δ) (du : δ ≤ 1/10)
    (t0 : 1/(2:ℝ)^j ≤ δ) (w : M j ((2:ℝ)^(i+1)*l) ≤ δ)
    {P : LawFam G} {S : Flat G} (q : Input G) (hp : Fits P S)
    (ph : 0 < h S P)
    (sp : Spread S (batch P (2^(i+1))) (((↑(2^(i+1):ℕ)):ℝ)*l)) :
    score S P l (2^(i+1)) / ((2:ℝ)^(i+1)*h S P) ≤
      (1+2*δ)/3 * B (i+2) l + 2*(1-δ)/3 * B i l := by
  rw [pow_succ' (2:ℕ) i] at sp
  have g := endpoint_score q hp sp (by positivity) t0 (by push_cast; rw [←pow_succ']; exact w)
  rw [← two_mul (2*2^i:ℕ),← pow_succ' (2:ℕ) i,← pow_succ' (2:ℕ) (i+1)] at g
  have a := (div_le_iff₀ (by positivity)).mp (score_ratio q hp ph i l)
  have b := (div_le_iff₀ (by positivity)).mp (score_ratio q hp ph (i+2) l)
  apply (div_le_iff₀ (by positivity)).mpr
  have x := mul_le_mul_of_nonneg_left a (show 0 ≤ 8-8*δ by linarith)
  have y := mul_le_mul_of_nonneg_left b (show 0 ≤ 1+2*δ by positivity)
  simp only [div_eq_mul_inv] at g ⊢
  simp only [pow_succ (2:ℝ)] at g x y ⊢
  linarith only [x,y,g]

lemma exact_step {i j : ℕ} {l δ : ℝ}
    (hd : 0 < δ) (du : δ ≤ 1/10)
    (t0 : 1/(2:ℝ)^j ≤ δ) (w : M j ((2:ℝ)^(i+1)*l) ≤ δ) :
    B (i+1) l ≤ (1+2*δ)/3 * B (i+2) l + 2*(1-δ)/3 * B i l := by
  have z : 0 ≤ (1+2*δ)/3 * B (i+2) l + 2*(1-δ)/3 * B i l := by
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
  have k := exact_ratio hd du t0 w q f pk v
  refine le_trans ?_ k
  exact div_le_div₀ (a.trans_le db).le db (by positivity)
     (mul_le_mul_of_nonneg_left dh (by positivity))

theorem exact_recurrence : ∃ K : ℝ, 1 ≤ K ∧ EndpointRecurrence B K := by
  obtain ⟨K,hK,k⟩ := scale_trial
  refine ⟨K,hK,?_⟩
  intro j l hl δ du
  have pK : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨t,t0,w⟩ := k _ (by positivity : 0 < (2:ℝ)^(j+1)*l) du
  exact exact_step (by positivity) du t0 w

theorem exact_batches :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ l : ℝ, 0 < l → M j l ≤ C*(2:ℝ)^j*l := by
  obtain ⟨K,hK,k⟩ := exact_recurrence
  obtain ⟨C,hC,b⟩ := endpoint_growth hK (fun l _ => B_zero l)
    (fun j l _ => B_nonneg j l) (fun j l _ => B_cap j l) k
  exact ⟨C,hC,fun j l hl => (M_le_B j l).trans (b j l hl)⟩

theorem exact_contraction :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ l : ℝ, 0 < l → WeakAll l (C*l) := by
  obtain ⟨C,hC,k⟩ := exact_batches
  refine ⟨1+4*C,le_add_of_nonneg_right (by positivity),?_⟩
  intro l hl G _ _ _ _ q S P hp sp
  rcases (h_nonneg hp).eq_or_lt with e|p
  · refine (h_sum_left S P P).trans ?_
    rw [← e,mul_zero]
  have a := (ratio_le q hp sp p 1).trans (k 1 l hl)
  rw [pow_one,pow_one,obs_two] at a
  linarith only [(div_le_iff₀ (by positivity : (0:ℝ) < 2*h S P)).mp a,mul_pos hl p]

#print axioms exact_contraction
end Dense50
