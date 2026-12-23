module
public import Dense50.Ratio
/-! Penalizing the maximal excess of the initial profile gives the same
normalized penalty at every adjacent batch and leaves the scale unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

variable {P Q : LawFam G} {S U T : Flat G} {l : ℝ}

def excess (S : Flat G) (P : LawFam G) (l : ℝ) : ℝ :=
  let f (T : Flat G) := profile S P T - l * tax S T
  f (Classical.choose (peak S f))

omit [DecidableEq G] in
lemma excess_peak (S : Flat G) (P : LawFam G) (l : ℝ) :
    ∃ T, T ≤ S ∧ profile S P T - l*tax S T = excess S P l ∧
      ∀ U, U ≤ S → profile S P U - l*tax S U ≤ excess S P l := by
  let f (T : Flat G) := profile S P T - l * tax S T
  have a := (peak S f).choose_spec
  exact ⟨_,a.1,rfl,a.2⟩

omit [DecidableEq G] in
lemma excess_nonneg (hp : Fits P S) (l : ℝ) : 0 ≤ excess S P l := by
  obtain ⟨_,_,_,h⟩ := excess_peak S P l
  simpa [profile_top hp,show tax S S=0 from sub_self _] using h S le_rfl

omit [DecidableEq G] in
lemma excess_zero (hp : Fits P S) (sp : Spread S P l) : excess S P l = 0 := by
  obtain ⟨T,ht,e,_⟩ := excess_peak S P l
  exact le_antisymm (e.ge.trans (sub_nonpos.mpr (sp T ht))) (excess_nonneg hp l)

omit [DecidableEq G] in
lemma excess_cut (P : LawFam G) (hu : U ≤ S) (l : ℝ) :
    excess U (cut P U) l ≤ excess S P l - profile S P U + l*tax S U := by
  obtain ⟨T,ht,e,_⟩ := excess_peak U (cut P U) l
  obtain ⟨_,_,_,b⟩ := excess_peak S P l
  have j := b T (ht.trans hu)
  rw [tax_add S U T] at j
  rw [profile_cut P S ht] at e
  linarith only [e,j]

def score (S : Flat G) (P : LawFam G) (l : ℝ) (m : ℕ) :=
  obs S P m - (m:ℝ)*excess S P l

lemma score_le (hp : Fits P S) (l : ℝ) (m : ℕ) : score S P l m ≤ (m:ℝ)*h S P :=
  (sub_le_self _ (mul_nonneg (by positivity) (excess_nonneg hp l))).trans (obs_upper hp)

theorem score_cut (hp : Fits P S) (l : ℝ) (m : ℕ) :
    ∃ U, U ≤ S ∧ h U (cut P U) ≤ h S P ∧
    score S P l m ≤ score U (cut P U) l m ∧
    Spread U (batch (cut P U) m) (m*l) := by
  obtain ⟨U,hu,e,k⟩ := excess_peak S (batch P m) (m*l)
  refine ⟨U,hu,?_,?_,?_⟩
  · rw [h_cut P S]
    exact sub_le_self _ (profile_nonneg hp hu)
  · rw [score,score,batch_obs_cut]
    have b := mul_le_mul_of_nonneg_left (excess_cut P hu l) (Nat.cast_nonneg (α:=ℝ) m)
    linarith only [b,e,excess_nonneg (batch_fits hp m) (m*l)]
  · intro T ht
    have g := k T (ht.trans hu)
    rw [tax_add S U T] at g
    rw [batch_profile S U T P m ht]
    linarith only [g,e]

def scores (j : ℕ) (l : ℝ) : Set ℝ :=
  {x | x = 0 ∨
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Fintype E) (_ : DecidableEq E)
      (_ : Module (ZMod 2) E) (_ : Input E) (S : Flat E) (P : LawFam E),
      Fits P S ∧ 0 < h S P ∧ x = score S P l (2^j) / ((2:ℝ)^j*h S P)}

def B (j : ℕ) (l : ℝ) := sSup (scores j l)

lemma scores_ne (j : ℕ) (l : ℝ) : (scores j l).Nonempty := ⟨0,Or.inl rfl⟩

lemma scores_one (j : ℕ) (l : ℝ) {x : ℝ} (a : x ∈ scores j l) : x ≤ 1 := by
  rcases a with rfl|⟨E,_,_,_,_,_,S,P,hp,p,rfl⟩
  · norm_num
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^j*h S P)).mpr
  simpa using (score_le hp l (2^j))

lemma B_bound (j : ℕ) (l : ℝ) : BddAbove (scores j l) := ⟨1,fun _ => scores_one j l⟩

lemma B_nonneg (j : ℕ) (l : ℝ) : 0 ≤ B j l :=
  le_csSup (B_bound j l) (Or.inl rfl)

lemma B_zero (l : ℝ) : B 0 l = 0 := by
  refine le_antisymm (csSup_le (scores_ne _ _) ?_) (B_nonneg _ _)
  rintro x (rfl|⟨E,_,_,_,_,_,S,P,hp,p,rfl⟩)
  · exact le_rfl
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  simpa [score,obs_one] using neg_nonpos.mpr (excess_nonneg hp l)

lemma B_cap (j : ℕ) (l : ℝ) : B j l ≤ 1 :=
  csSup_le (scores_ne _ _) (fun _ => scores_one _ _)

lemma score_ratio (q : Input G) (hp : Fits P S) (ph : 0 < h S P) (j : ℕ) (l : ℝ) :
    score S P l (2^j) / ((2:ℝ)^j*h S P) ≤ B j l := by
  apply le_csSup (B_bound _ _)
  exact Or.inr ⟨G,inferInstance,inferInstance,inferInstance,inferInstance,q,S,P,hp,ph,rfl⟩

lemma M_le_B (j : ℕ) (l : ℝ) : M j l ≤ B j l := by
  refine csSup_le (ratios_ne _ _) ?_
  rintro x (rfl|⟨E,_,_,_,_,q,S,P,hp,sp,p,rfl⟩)
  · exact B_nonneg _ _
  simpa [score,excess_zero hp sp] using score_ratio q hp p j l

#print axioms score_cut
#print axioms M_le_B
end Dense50
