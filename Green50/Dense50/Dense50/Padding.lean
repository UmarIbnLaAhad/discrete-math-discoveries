module
public import Dense50.TestBlocks
public import Dense50.Rows
/-! Append extra coordinates to obtain the exact specified densities,
while keeping all shift tests on the old coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50.Lower
variable {I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] [DecidableEq D]

variable {G H : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]

lemma pair_set {A : Finset G} {B : Finset H} (a : A.Nonempty) (b : B.Nonempty) :
    unifOn (a.product b) = (unifOn a).pair (unifOn b) := by
  ext z
  change (unifOn _).p z = (unifOn a).p z.1 * (unifOn b).p z.2
  rw [unif_mass,unif_mass,unif_mass,card_product,Nat.cast_mul,mul_inv]
  by_cases c : z.1 ∈ A <;> by_cases d : z.2 ∈ B <;> simp [c,d]

omit [DecidableEq G] [DecidableEq H] in
lemma pair_drop (p : Point G) (q : Point H) (f : G → ℝ) :
    expect (p.pair q) (fun z => f z.1) = expect p f := by
  simp only [expect,Point.pair,Fintype.sum_prod_type,independent,
    ←sum_mul,←mul_sum,q.law.2,mul_one]

variable [AddCommGroup G] [Module F G] [AddCommGroup H] [Module F H]

lemma pair_sums (p r : Point G) (q t : Point H) :
    (p.pair q) + (r.pair t) = (p+r).pair (q+t) := by
  ext ⟨x,y⟩
  change ((p.pair q).plus (r.pair t)).p (x,y) = (p.plus r).p x * (q.plus t).p y
  simp only [Point.plus_formula,Point.pair,Fintype.sum_prod_type,independent,
    Prod.fst_add,Prod.snd_add,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

omit [Module F G] [Module F H] in
lemma pair_unit :
    (0 : Point G).pair (0 : Point H) = 0 := by
  ext ⟨x,y⟩
  change (if x=0 then (1:ℝ) else 0) * (if y=0 then 1 else 0) =
    (if (x,y) = (0,0) then 1 else 0)
  by_cases a : x=0 <;> simp [a]

omit [DecidableEq I] in
lemma pair_all (p : I → Point G) (q : I → Point H) :
    (∑ i, (p i).pair (q i)) = (∑ i, p i).pair (∑ i, q i) := by
  classical
  generalize (@univ I _) = s
  induction s using Finset.induction_on with
  | empty => simp [pair_unit]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,sum_insert hi,ih,pair_sums]

omit [DecidableEq G] [DecidableEq H] [Module F G] [Module F H] in
lemma gap_project (p : Point G) (q : Point H) (f : G → ℝ) (v : G × H) :
    gap (p.pair q) (fun x => f x.1) v = gap p f v.1 := by
  rw [gap,gap,pair_drop]
  exact congrArg (fun u => expect p f - u) (pair_drop p q (fun x => f (v.1+x)))

def padding (n r : ℕ) : Finset (Row n) :=
  Classical.choose (Finset.exists_subset_card_eq (s:=univ) (n:=2^(n-r))
    (show 2^(n-r) ≤ (univ : Finset (Row n)).card by
      rw [card_univ,size_row]
      exact pow_le_pow_right₀ (by decide) (Nat.sub_le _ _)))

lemma pad_size (n r : ℕ) : (padding n r).card = 2^(n-r) := by
  unfold padding
  exact (Classical.choose_spec (Finset.exists_subset_card_eq (s:=univ) (n:=2^(n-r))
    (show 2^(n-r) ≤ (univ : Finset (Row n)).card by
      rw [card_univ,size_row]
      exact pow_le_pow_right₀ (by decide) (Nat.sub_le _ _)))).2

lemma pad_ne (n r : ℕ) : (padding n r).Nonempty :=
  card_pos.mp (by rw [pad_size]; positivity)

abbrev Ambient (d b n : ℕ) := Rows d b × Row n

def filled (n d b m t : ℕ) : Finset (Ambient d b n) :=
  setBlocks (Fin d) (shape b m) ×ˢ padding n (t-d*(b/m))

lemma filled_ne (n d t : ℕ) {b m : ℕ} (o : Odd m) (c : m ∣ b) :
    (filled n d b m t).Nonempty :=
  (blocks_ne _ (shape_ne o c)).product (pad_ne _ _)

lemma filled_size {n d b m t : ℕ} (o : Odd m) (c : m ∣ b) (u : d*(b/m) ≤ t) (l : t ≤ n) :
    (filled n d b m t).card * 2^t = Fintype.card (Ambient d b n) := by
  let y := (setBlocks (Fin d) (shape b m)).card
  rw [filled,card_product,pad_size,Fintype.card_prod,size_rows,size_row]
  calc
    y * 2^(n-(t-d*(b/m)))*2^t = y*2^(n+(d*(b/m))) := by rw [mul_assoc,←pow_add];congr 2;omega
    _ = 2^(d*b)*2^n := by
      rw [pow_add,← size_outer d o c]
      ring

#print axioms filled_size
end Dense50.Lower
