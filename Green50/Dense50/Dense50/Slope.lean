module
public import Dense50.Universal
/-! The maximal fraction of entropy lost on one quotient controls the
strong data processing coefficient at uniform input. Preliminary facts. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family
variable {P Q : LawFam G} {S T : Flat G} {t l C : ℝ}

theorem sum_switch (S : Flat G) (P Q : LawFam G) :
    h S (addLaw P Q) = h S (addLaw Q P) := by
  simp only [h,addLaw,avg_bind,avg_map]
  rw [exchange P Q (fun p q => loss S (p.plus q))]
  exact Q.avg_congr fun i _ => P.avg_congr fun j _ =>
    congrArg (loss S) (Point.plus_comm _ _)

omit [DecidableEq G] in
lemma cap_bot : cap (⊥ : Flat G) = 0 := by
  have c := Fintype.card_unique (α:=(⊥ : Flat G))
  rw [cap,c,Nat.cast_one,Real.log_one]

lemma bottom_h (_hp : Fits P S) : profile S P ⊥ = h S P := by
  have e : h ⊥ (cut P ⊥) ≤ 0 := by
    rw [h_as_avg,cap_bot]
    apply sub_nonpos.mpr
    exact (avg_const _ 0).symm.le.trans
      (Family.avg_le _ fun i _ => entropy_nonneg ((cut P ⊥).val i).law)
  rw [h_cut P S] at e
  exact le_antisymm (prof_le _ _ _) (sub_nonpos.mp e)

omit [DecidableEq G] in
lemma spread_one (S : Flat G) (P : LawFam G) : Spread S P 1 := by
  intro T _
  rw [one_mul,profile]
  apply sub_le_self
  exact (avg_const _ 0).symm.le.trans
    (Family.avg_le _ fun i _ => entropy_nonneg ((P.val i).proj T).law)

omit [DecidableEq G] in
lemma tax_pos (e : T < S) : 0 < tax S T := by
  have a := tax_strict e
  rw [tax_add ⊤ S T] at a
  linarith only [a]

omit [DecidableEq G] in
lemma card_lt_cap (e : cap T < cap S) : Fintype.card T < Fintype.card S := by
  exact (Nat.cast_lt (α:=ℝ)).mp ((Real.log_lt_log_iff (by positivity) (by positivity)).mp e)

omit [DecidableEq G] in
lemma cap_lt_sub (e : T < S) : cap T < cap S := sub_pos.mp (tax_pos e)

def Homog (S : Flat G) (P : LawFam G) (t : ℝ) :=
  Spread S P t ∧ h S P = t*cap S

def Slice (S : Flat G) (P : LawFam G) (t : ℝ) (U : Flat G) :=
  ⊥ < U ∧ U < S ∧ profile S P U = t*tax S U ∧
    Spread S P t ∧ Spread U (cut P U) t

lemma max_slope (hp : Fits P S) (pos : 0 < h S P) (sp : Spread S P t) :
    ∃ s : ℝ, 0 < s ∧ s ≤ t ∧
      (Homog S P s ∨ ∃ U, Slice S P s U) := by
  have f : profile S P ⊥ = h S P := bottom_h hp
  have sb : (⊥ : Flat G) < S := by
    refine lt_of_le_of_ne bot_le ?_
    intro e
    rw [e,profile_top hp] at f
    exact pos.ne f
  let w T := profile S P T / tax S T
  obtain ⟨U,hu,e⟩ := peak S w
  have v : 0 < w U := lt_of_lt_of_le (by
    unfold w
    rw [f]
    exact div_pos pos (tax_pos sb)) (e ⊥ bot_le)
  have us : U < S := lt_of_le_of_ne hu (by
    rintro rfl
    simp [w,profile_top hp] at v)
  have eq : profile S P U = w U * tax S U := (div_mul_cancel₀ _ (tax_pos us).ne').symm
  have p : Spread S P (w U) := by
    intro T ht
    rcases ht.eq_or_lt with rfl|k
    · rw [profile_top hp,show tax T T=0 from sub_self _,mul_zero]
    exact (div_le_iff₀ (tax_pos k)).mp (e _ ht)
  refine ⟨w U,v,(div_le_iff₀ (tax_pos us)).mpr (sp U hu),?_⟩
  rcases (bot_le : (⊥ : Flat G) ≤ U).eq_or_lt with rfl|ub
  · left
    refine ⟨p,?_⟩
    rwa [f,tax,cap_bot,sub_zero] at eq
  right
  refine ⟨U,ub,us,eq,p,?_⟩
  intro V hv
  have b := p V (hv.trans hu)
  rw [profile_cut _ S hv]
  rw [tax_add S U V] at b
  linarith only [b,eq]

private lemma homog_order (base : ∀ a : ℝ, 0 < a → WeakAll a (C*a))
    (q : Input G) (hc : 0 < C) (hp : Fits P S) (hq : Fits Q S)
    (xp : Homog S P l) (xq : Homog S Q t) (pl : 0 < l)
    (pt : 0 < t) (e : t ≤ l) :
    h S (addLaw Q P) ≤ (16*C)*l*t*cap S := by
  have j : h S Q ≤ 1*(t/l)*h S P := by
    rw [one_mul,xp.2,xq.2,←mul_assoc,div_mul_cancel₀ _ pl.ne']
  have b : Spread S Q (1*(t/l*l)) := by
    rw [one_mul,div_mul_cancel₀ _ pl.ne']
    exact xq.1
  have a := asymm (β:=1) q hp hq (div_pos pt pl) ((div_le_one pl).mpr e)
    pl (by norm_num : (0:ℝ)<1) hc (fun x hx => by rw [rpow_one]; exact base x hx)
    xp.1 b j
  rw [rpow_one,rpow_one,div_mul_cancel₀ _ pl.ne',xp.2] at a
  linarith only [a]

theorem homog_sum (base : ∀ a : ℝ, 0 < a → WeakAll a (C*a))
    (q : Input G) (hc : 0 < C) (hp : Fits P S) (hq : Fits Q S)
    (xp : Homog S P l) (xq : Homog S Q t) (pl : 0 < l) (pt : 0 < t) :
    h S (addLaw P Q) ≤ (16*C)*l*t*cap S := by
  rcases le_total t l with e|e
  · rw [sum_switch]
    exact homog_order base q hc hp hq xp xq pl pt e
  rw [mul_right_comm (16*C) l t]
  exact homog_order base q hc hq hp xq xp pt pl e

#print axioms max_slope
#print axioms homog_sum
end Dense50
