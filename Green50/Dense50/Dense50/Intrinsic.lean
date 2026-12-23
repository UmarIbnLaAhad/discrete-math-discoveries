module
public import Dense50.Slope
/-! Intrinsic relative-entropy contraction at uniform input, including
different channels and a slack term for the residual induction. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

variable {P Q : LawFam G} {S U : Flat G} {l b t C : ℝ}

def Budget (S : Flat G) (P : LawFam G) (l b : ℝ) :=
  ∀ T : Flat G, T ≤ S → profile S P T ≤ l*tax S T+b

def SD (K : ℝ) (n : ℕ) :=
  ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module (ZMod 2) E],
    ∀ (S : Flat E), Fintype.card S ≤ n → ∀ (P Q : LawFam E)
      (l b t : ℝ), Fits P S → Fits Q S → 0 ≤ l → 0 ≤ b → 0 ≤ t →
      Budget S P l b → Spread S Q t → h S (addLaw P Q) ≤ K*(l*h S Q+t*b)

omit [DecidableEq G] in
lemma Spread.budget (sp : Spread S P l) : Budget S P l 0 := by
  intro T ht
  rw [add_zero]
  exact sp T ht

omit [DecidableEq G] in
lemma Budget.cut (sp : Budget S P l b) (hu : U ≤ S) :
    Budget U (Dense50.cut P U) l (l*tax S U+b-profile S P U) := by
  intro T ht
  have e := sp T (ht.trans hu)
  rw [tax_add S U T] at e
  rw [profile_cut P S ht]
  linarith only [e]

lemma Budget.total (hp : Fits P S) (sp : Budget S P l b) :
    h S P ≤ l*cap S + b := by
  have a := sp ⊥ bot_le
  rwa [bottom_h hp,tax,cap_bot,sub_zero] at a

lemma slice_bound {K : ℝ} (ck : 0 < K)
    (ih : ∀ m : ℕ, m < Fintype.card S → SD K m)
    (hp : Fits P S) (hq : Fits Q S) (hl : 0 ≤ l) (hb : 0 ≤ b)
    (sp : Budget S P l b) {s : ℝ} (ps : 0 < s) (st : s ≤ t)
    (u : Slice S Q s U) : h S (addLaw P Q) ≤ K*(l*h S Q+t*b) := by
  obtain ⟨pu,us,f,w,v⟩ := u
  have p : cap U < cap S := cap_lt_sub us
  have pe : Fintype.card (pushFlat S U) < Fintype.card S := by
    have a : cap (pushFlat S U) < cap S := by
      rw [pushFlat,cap_map us.le,tax]
      have tu := cap_lt_sub pu
      rw [cap_bot] at tu
      linarith
    exact (Nat.cast_lt (α:=ℝ)).mp ((Real.log_lt_log_iff (by positivity) (by positivity)).mp a)
  have a := ih _ pe (G ⧸ U) (pushFlat S U) le_rfl _ _ _ _ _
    (fits_push hq us.le) (fits_push hp us.le) ps.le le_rfl (by norm_num : (0:ℝ)≤1)
    (spread_push w us.le).budget (spread_one _ _)
  rw [sum_switch,←add_push,h_push _ us.le,h_push _ us.le,mul_zero,add_zero] at a
  have y := ih _ (card_lt_cap p) G U le_rfl _ _ _ _ _
    (fits_cut P U) (fits_cut Q U) hl (sub_nonneg.mpr (sp U us.le)) ps.le
    (sp.cut us.le) v
  rw [h_cut Q S,f] at y
  have g := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right st hb) ck.le
  linarith only [g,y,a,h_cut_sum S U P Q]

lemma homogeneous_bound (base : ∀ a : ℝ, 0 < a → WeakAll a (C*a))
    (q : Input G) (hc : 0 < C)
    (ih : ∀ m : ℕ, m < Fintype.card S → SD (16*C) m)
    (hp : Fits P S) (hq : Fits Q S) (pp : 0 < h S P)
    (sq : Homog S Q t) (pt : 0 < t) :
    h S (addLaw P Q) ≤ (16*C)*t*h S P := by
  obtain ⟨s,ps,s1,hsp|⟨U,u⟩⟩ := max_slope hp pp (spread_one S P)
  · refine (homog_sum base q hc hp hq hsp sq ps pt).trans_eq ?_
    rw [hsp.2]
    ring
  · rw [sum_switch]
    have a := slice_bound (by positivity : 0 < 16*C) ih hq hp pt.le le_rfl
      sq.1.budget ps s1 u
    simpa only [mul_zero,add_zero,mul_assoc] using a

theorem sd_all (base : ∀ a : ℝ, 0 < a → WeakAll a (C*a))
    (q : AllInput) (hc : 0 < C) (n : ℕ) : SD (16*C) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ _ _ _ S sn P Q l b t hp hq hl hb ht sp sq
    have k : ∀ m : ℕ, m < Fintype.card S → SD (16*C) m :=
      fun m hm => ih m (hm.trans_le sn)
    rcases (h_nonneg hp).eq_or_lt with z|p
    · exact (h_sum_left S P Q).trans (by rw [←z]; have := h_nonneg hq; positivity)
    rcases (h_nonneg hq).eq_or_lt with z|x
    · rw [sum_switch]
      exact (h_sum_left S Q P).trans (by rw [←z]; positivity)
    obtain ⟨s,ps,st,u|⟨U,g⟩⟩ := max_slope hq x sq
    · have v := homogeneous_bound base (q E) hc k hp hq p u ps
      rw [u.2]
      refine v.trans ?_
      have a := mul_le_mul_of_nonneg_left (sp.total hp) (show 0 ≤ (16*C)*s by positivity)
      have d := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right st hb)
        (show 0 ≤ 16*C by positivity)
      linarith only [a,d]
    · exact slice_bound (by positivity) k hp hq hl hb sp ps st g

/-- An absolute constant controls the loss for every input, including
independently labelled families. The coefficient l only concerns P. -/
theorem sdpi :
    ∃ K : ℝ, 0 < K ∧
    ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module (ZMod 2) E],
      ∀ (S : Flat E) (P Q : LawFam E) (l : ℝ), 0 ≤ l → Fits P S → Fits Q S →
        Spread S P l → h S (addLaw P Q) ≤ K*l*h S Q := by
  obtain ⟨C,hC,f⟩ := exact_contraction
  have cp := zero_lt_one.trans_le hC
  refine ⟨16*C,by positivity,?_⟩
  intro E _ _ _ _ S P Q l pl hp hq sp
  have a := sd_all f all_input cp _ E S le_rfl P Q _ _ _ hp hq pl le_rfl
    zero_le_one sp.budget (spread_one S Q)
  simpa only [mul_zero,add_zero,mul_assoc] using a

#print axioms sdpi
end Dense50
