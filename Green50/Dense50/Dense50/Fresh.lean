module
public import Dense50.Profile
public import Dense50.Scale

/-! The second label must be independent of the first, but a quotient
for a sum component may be chosen separately for every pair of labels. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]


open Family
variable {S U T : Flat G} {P Q : LawFam G} {l c : ℝ}

theorem fresh (hp : Fits P S) (hq : Fits Q S)
    (hl : 0 ≤ l) (hs : Spread S Q l) (hc : 0 < c)
    (ψ : Point G → ℝ)
    (step : ∀ k : Point G, k.within S → ∃ T, T ≤ S ∧
      ψ k ≤ profile S (Family.pure k) T - c * tax S T) :
    (addLaw P Q).avg ψ ≤ (l / c) * h S P := by
  rw [addLaw,avg_bind,h,← avg_mul]
  apply P.avg_le
  intro i hi
  let p := P.val i
  have hu : p.within S := hp i hi
  obtain ⟨U,hU,b,sp⟩ := regular (pure_fit hu) c
  have e := hs U hU
  rw [avg_map]
  have k : (Q.avg fun q => ψ (p.plus q)) ≤
      Q.avg (fun q => profile S (Family.pure q) U) := by
    apply Q.avg_le
    intro j hj
    have hv := hq j hj
    obtain ⟨T,ht,w⟩ := step _ (Point.plus_within hu hv)
    have a := point_fresh hu hv hU ht
    have u := sp (U⊓T) inf_le_left
    rw [profile_cut _ S inf_le_left] at u
    refine w.trans ?_
    linarith only [u,a,mul_le_mul_of_nonneg_left (tax_inf_le hU ht) hc.le]
  have qeq : (Q.avg fun q => profile S (Family.pure q) U) = profile S Q U := by
    simp only [profile,avg_pure,avg_sub,avg_const]
  rw [qeq] at k
  refine k.trans (e.trans ?_)
  rw [h,avg_pure] at b
  have b' : tax S U ≤ loss S p / c := (le_div_iff₀ hc).mpr (by rwa [mul_comm])
  have s := mul_le_mul_of_nonneg_left b' hl
  change l * tax S U ≤ l / c * loss S p
  rwa [div_mul_eq_mul_div, mul_div_assoc]

lemma obs_upper {m : ℕ} (hp : Fits P S) :
    obs S P m ≤ (m:ℝ)*h S P := sub_le_self _ (h_nonneg (batch_fits hp _))

lemma obs_mono (hp : Fits P S) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    obs S P a ≤ obs S P b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b h ih =>
    rw [obs_add S P (show 0 < b by omega) (show 0 < 1 by decide),obs_one,add_zero]
    exact ih.trans (le_add_of_nonneg_right (h_nonneg (fits_sum (batch_fits hp _) (batch_fits hp _))))

lemma obs_pos (hp : Fits P S) {m : ℕ} (hm : 1 ≤ m) : 0 ≤ obs S P m := by
  rw [← obs_one S P]
  exact obs_mono hp le_rfl hm

lemma batch_le (hp : Fits P S) {m : ℕ} (hm : 1 ≤ m) :
    h S (batch P m) ≤ (m:ℝ)*h S P := sub_nonneg.mp (obs_pos hp hm)
