module
public import Dense50.Mixed

/-! A single supremum across all finite binary spaces. The competing
ratios have a positive denominator, and zero is always admissible. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

def ratios (j : ℕ) (l : ℝ) : Set ℝ :=
  {x | x = 0 ∨
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Fintype E) (_ : DecidableEq E)
      (_ : Module (ZMod 2) E) (_ : Input E) (S : Flat E) (P : LawFam E),
      Fits P S ∧ Spread S P l ∧ 0 < h S P ∧
      x = obs S P (2^j) / ((2:ℝ)^j*h S P)}

def M (j : ℕ) (l : ℝ) := sSup (ratios j l)

lemma ratios_ne (j : ℕ) (l : ℝ) : (ratios j l).Nonempty := ⟨0,Or.inl rfl⟩

lemma ratios_one (j : ℕ) (l : ℝ) {x : ℝ} (a : x ∈ ratios j l) : x ≤ 1 := by
  rcases a with rfl|⟨E,_,_,_,_,_,S,P,hp,_,p,rfl⟩
  · norm_num
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^j*h S P)).mpr
  simpa using (obs_upper (m:=2^j) hp)

lemma M_bound (j : ℕ) (l : ℝ) : BddAbove (ratios j l) := ⟨1,fun _ => ratios_one j l⟩

lemma M_nonneg (j : ℕ) (l : ℝ) (_hl : 0 < l) : 0 ≤ M j l :=
  le_csSup (M_bound j l) (Or.inl rfl)

lemma M_zero (l : ℝ) (hl : 0 < l) : M 0 l = 0 := by
  refine le_antisymm (csSup_le (ratios_ne _ _) ?_) (M_nonneg _ _ hl)
  rintro x (rfl|⟨E,_,_,_,_,_,S,P,_,_,_,rfl⟩)
  · exact le_rfl
  simp [obs_one]

lemma M_cap (j : ℕ) (l : ℝ) (_hl : 0 < l) : M j l ≤ 1 :=
  csSup_le (ratios_ne _ _) (fun _ => ratios_one _ _)

lemma ratio_le (q : Input G) {P : LawFam G} {S : Flat G} {l : ℝ}
    (hp : Fits P S) (sp : Spread S P l) (ph : 0 < h S P) (j : ℕ) :
    obs S P (2^j) / ((2:ℝ)^j*h S P) ≤ M j l := by
  apply le_csSup (M_bound _ _)
  exact Or.inr ⟨G,inferInstance,inferInstance,inferInstance,inferInstance,q,S,P,hp,sp,ph,rfl⟩

theorem M_witness : CurvWitnesses M := by
  intro R hr
  obtain ⟨C,hC,hm⟩ := mixed_all (show (0:ℝ) < 1 / ((↑((2:ℕ)^R)):ℝ)^2 by positivity)
  refine ⟨C,hC,?_⟩
  intro j l hl x xp xl
  obtain ⟨y,hY,hy⟩ := exists_lt_of_lt_csSup (ratios_ne (j+1) l) xl
  rcases hY with rfl | ⟨E,_,_,_,_,q,S,P,hp,sp,p,rfl⟩
  · exact False.elim ((lt_asymm xp hy))
  have jp : 1 ≤ (2:ℕ)^j := one_le_pow₀ (by norm_num)
  have ap : 0 < (2:ℕ)^(j+1) := by positivity
  obtain ⟨U,_,dh,db,v,w⟩ := common hp sp (2^(j+1)) ap
  let K := cut P U
  have hu : Fits K U := fits_cut _ _
  have k := (lt_div_iff₀ (by positivity : 0 < (2:ℝ)^(j+1)*h S P)).mp hy
  have a : x*((2:ℝ)^(j+1)*h U K) < obs U K (2^(j+1)) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left dh (by positivity)) xp.le) (k.trans_le db)
  have b := obs_upper hu (m:=2^(j+1))
  push_cast at b
  have pk : 0 < h U K := by
    by_contra! z
    have d := le_antisymm z (h_nonneg hu)
    rw [d,mul_zero,mul_zero] at a
    rw [d,mul_zero] at b
    exact a.not_ge b
  refine ⟨h U K,obs U K,pk,fun _ => obs_pos hu,fun _ _ => obs_mono hu,?_,
     ((lt_div_iff₀ (by positivity)).mpr a).le,ratio_le q hu v pk _,ratio_le q hu v pk _⟩
  apply curve q jp hC hm hl.le hu
  rwa [← pow_succ']

theorem contraction {β : ℝ} (hβ : 0 < β) (hb : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℝ, 0 < l → WeakAll l (C*l^β) := by
  obtain ⟨C,hC,k⟩ := power_of_witnesses M_zero M_nonneg M_cap M_witness hβ hb
  refine ⟨2*C,by positivity,?_⟩
  intro l hl G _ _ _ _ q S P hp sp
  rcases (h_nonneg hp).eq_or_lt with e|p
  · refine (h_sum_left S P P).trans ?_
    rw [← e,mul_zero]
  have a := (ratio_le q hp sp p 1).trans (k l hl)
  rw [pow_one,pow_one,obs_two] at a
  linarith only [(div_le_iff₀ (by positivity : (0:ℝ) < 2*h S P)).mp a]

#print axioms contraction
end Dense50
