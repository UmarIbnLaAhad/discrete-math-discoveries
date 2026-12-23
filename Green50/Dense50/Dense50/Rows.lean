module
public import Dense50.BlockSignal
public import Dense50.BlockNumbers

/-! Actual finite sets with all the primary block requirements. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50.Lower
variable {I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] [DecidableEq D]

variable {b m : ℕ}

def layout (e : m ∣ b) : Fin (b/m) × Fin m ≃ Fin b :=
  finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel e))

abbrev Row (b : ℕ) := Cube (Fin b)
abbrev Rows (d b : ℕ) := Fin d → Row b

lemma size_row (b : ℕ) : Fintype.card (Row b) = 2^b := by
  simp [Row,Cube,F,ZMod.card]

lemma size_rows (d b : ℕ) : Fintype.card (Rows d b) = 2^(d*b) := by
  change Fintype.card (Fin d → Row b) = _
  rw [Fintype.card_fun,size_row,Fintype.card_fin,←pow_mul,Nat.mul_comm]

def shape (b m : ℕ) : Finset (Row b) :=
  if m=b then ball (Fin b)
  else if h : m ∣ b then assembly (layout h) (ball (Fin m)) else ∅

@[simp] lemma shape_self (b : ℕ) : shape b b = ball (Fin b) := by simp [shape]

lemma half_size (o : Odd m) : 2*(ball (Fin m)).card = 2^m := by
  rw [ball_card (by simpa using o : Odd (Fintype.card (Fin m)))]
  exact size_row m

lemma half_ne (o : Odd m) : (ball (Fin m)).Nonempty := by
  apply card_pos.mp
  have p : 0 < 2*(ball (Fin m)).card := by rw [half_size o]; positivity
  omega

lemma shape_ne (o : Odd m) (d : m ∣ b) : (shape b m).Nonempty := by
  by_cases h : m=b
  · subst m; rw [shape_self]; exact half_ne o
  simpa only [shape,ite_eq_right h,dite_eq_left d] using assembly_ne (layout d) (half_ne o)

lemma shape_size (o : Odd m) (d : m ∣ b) : 2^(b/m)*(shape b m).card = 2^b := by
  by_cases h : m=b
  · subst m; rw [shape_self,Nat.div_self o.pos,pow_one]; exact half_size o
  rw [shape,ite_eq_right h,dite_eq_left d,assembly,card_map,block_size,Fintype.card_fin,
      ←mul_pow,half_size o,←pow_mul,Nat.mul_div_cancel' d]

lemma shape_one (o : Odd m) (d : m ∣ b) (i : Fin b) :
    fourier (unifOn (shape_ne o d)) {i} = tie m := by
  have k : Odd (Fintype.card (Fin m)) := by simpa using o
  have y (j : Fin m) : fourier (unifOn (half_ne o)) {j} = tie m := by
    rw [fourier_ball k (half_ne o) (singleton_nonempty j),coeff_maj_singleton k,Fintype.card_fin]
  by_cases h : m=b
  · subst m
    simpa only [shape_self] using y i
  simpa only [shape,ite_eq_right h,dite_eq_left d] using singleton_assemble (layout d) (half_ne o) y i

lemma shape_cap (o : Odd m) (d : m ∣ b) {s : Finset (Fin b)} (n : s.Nonempty) :
    |fourier (unifOn (shape_ne o d)) s| ≤ tie m := by
  have k : Odd (Fintype.card (Fin m)) := by simpa using o
  have y (w : Finset (Fin m)) (hw : w.Nonempty) :
      |fourier (unifOn (half_ne o)) w| ≤ tie m := by
    rw [fourier_ball k (half_ne o) hw]
    simpa only [Fintype.card_fin] using abs_coeff_maj k hw
  by_cases h : m=b
  · subst m
    simpa only [shape_self] using y s n
  simpa only [shape,ite_eq_right h,dite_eq_left d] using cap_assemble (layout d) (half_ne o) y n

lemma shape_first (o : Odd m) (d : m ∣ b) (eq : m=b)
    (s : Finset (Fin b)) (n : s.Nonempty) :
    fourier (unifOn (shape_ne o d)) s = coeff maj s := by
  subst m
  simpa only [shape_self] using
    fourier_ball (show Odd (Fintype.card (Fin b)) by simpa using o) (half_ne o) n

omit [Fintype I] [DecidableEq I] in
lemma row_profile (i₀ : I) (L : I → ℕ) (odd : Odd b) (e : L i₀=b)
    (o : ∀ i, Odd (L i)) (d : ∀ i, L i ∣ b) :
    Profile (fun i => unifOn (shape_ne (o i) (d i))) i₀
      (fun i => tie (L i)) := by
  exact ⟨by simpa using odd,shape_first (o i₀) (d i₀) e,fun i => shape_one (o i) (d i),
         fun i _ h => shape_cap (o i) (d i) h,fun _ => tie_pos _⟩

lemma size_outer (a : ℕ) (o : Odd m) (d : m ∣ b) :
    2^(a*(b/m))*(setBlocks (Fin a) (shape b m)).card = 2^(a*b) := by
  rw [block_size,Fintype.card_fin,Nat.mul_comm a (b/m),pow_mul,←mul_pow,shape_size o d,
    ←pow_mul,Nat.mul_comm]

#print axioms row_profile
end Dense50.Lower
