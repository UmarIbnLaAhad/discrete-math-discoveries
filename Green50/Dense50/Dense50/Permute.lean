module
public import Dense50.Mean

/-! A convolution of labelled mixtures includes every ordering of a
given set of distinct labels. Event probabilities are linear in each
input law, so their squared oscillations have a factorial lower bound. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family

def unitLaw (G : Type) [Fintype G] [Zero G] [DecidableEq G] : Point G :=
  ⟨fun x => if x=0 then 1 else 0, fun _ => ite_nonneg zero_le_one le_rfl, by simp⟩

lemma unit_plus (p : Point G) : (unitLaw G).plus p = p := by
  ext x
  rw [Point.plus_formula]
  simp [unitLaw,ite_mul]

instance : Zero (Point G) := ⟨unitLaw G⟩
instance : Add (Point G) := ⟨Point.plus⟩
instance : AddCommMonoid (Point G) where
  zero := unitLaw G
  add := Point.plus
  add_assoc := Point.plus_assoc
  add_comm := Point.plus_comm
  zero_add := unit_plus
  add_zero p := (Point.plus_comm _ _).trans (unit_plus p)
  nsmul := nsmulRec
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl

omit [Module (ZMod 2) G] in
lemma add_eq_plus (a b : Point G) : a+b = a.plus b := rfl

variable {E : Type} [Fintype E]

def familyOn (a : E → Point G) {p : E → ℝ} (hp : Law p) : LawFam G :=
  ⟨E,p,hp,a⟩

omit [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G] in
lemma avg_on (a : E → Point G) {p : E → ℝ} (hp : Law p) (f : Point G → ℝ) :
    (familyOn a hp).avg f = ∑ i, p i*f (a i) := rfl

def iterate (P : LawFam G) (f : Point G → ℝ) (x : Point G) : ℕ → ℝ
  | 0 => f x
  | n+1 => P.avg (fun y => iterate P f (x+y) n)

omit [Module (ZMod 2) G] in
lemma iterate_nonneg (P : LawFam G) (f : Point G → ℝ) (hf : ∀ p, 0 ≤ f p)
    (x : Point G) (n : ℕ) : 0 ≤ iterate P f x n := by
  induction n generalizing x with
  | zero => exact hf _
  | succ n ih =>
    rw [iterate]
    exact (avg_const P 0).symm.le.trans (P.avg_le fun _ _ => ih _)

lemma iterate_fold (P : LawFam G) (f : Point G → ℝ) (x : Point G) (n : ℕ) :
    iterate P f x (n+1) = (foldLaw P n).avg (fun y => f (x+y)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterate,foldLaw]
    simp only [ih,addLaw,avg_bind,avg_map]
    rw [exchange P (foldLaw P n) (fun y z => f (x+y+z))]
    apply Family.avg_congr
    intro i _
    apply Family.avg_congr
    intro j _
    rw [add_right_comm x,add_assoc]
    rfl

lemma avg_translate {P : LawFam G} {p : Point G} (a : Mean P p)
    (x : Point G) (v : G) (A : G → Bool) :
    (P.avg fun q => swing (x+q) v A) = swing (x+p) v A := by
  have b : Mean (Family.pure x) x := fun _ => avg_pure _ _
  have f := mean_sum b a
  have g (D : G → Bool) := f.test D
  simp only [addLaw,avg_bind,avg_pure,avg_map] at g
  simp only [add_eq_plus,swing,avg_sub,g]

lemma avg_fiber_sq (p x : Point G) (T : Flat G) (v : G) (A : G → Bool) :
    (swing (x+p) v A)^2 ≤ (p.fibers T).avg (fun q => swing (x+q) v A ^ 2) := by
  have a : Mean (p.fibers T) p := by
    intro k
    simpa only [cut,avg_bind,avg_pure] using mean_cut p T k
  rw [←avg_translate a x v A]
  exact avg_sq _ _

variable [DecidableEq E]

theorem mixed_factor (a : E → Point G) {p : E → ℝ} (hp : Law p)
    (T : Flat G) (v : G) (D : G → Bool) (S : Finset E) (x : Point G) :
    (S.card.factorial:ℝ) * (∏ i ∈ S, p i) * swing (x + ∑ i ∈ S, a i) v D ^ 2 ≤
      iterate (cut (familyOn a hp) T) (fun y => swing y v D ^ 2) x S.card := by
  let R := cut (familyOn a hp) T
  let f (y : Point G) := swing y v D ^ 2
  induction S using Finset.strongInductionOn generalizing x
  next S ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · simp [e,iterate]
    obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ne).ne'
    rw [en,iterate]
    let k (i : E) := (a i).fibers T
    have u (i : E) (hi : i ∈ S) :
        (n.factorial:ℝ) * (∏ j ∈ S, p j) * swing (x + ∑ j ∈ S, a j) v D ^ 2 ≤
        p i * (k i).avg (fun y => iterate R f (x+y) n) := by
      let U := S.erase i
      have ce : U.card = n := by rw [show U=S.erase i from rfl,card_erase_of_mem hi,en];rfl
      have m : 0 ≤ (∏ j ∈ U, p j) := prod_nonneg (fun j _ => hp.1 j)
      have l : (k i).avg (fun y =>
          (n.factorial:ℝ)*(∏ j ∈ U,p j)*swing (x+y+∑ j ∈ U,a j) v D^2) ≤
          (k i).avg (fun y => iterate R f (x+y) n) := by
        apply Family.avg_le
        intro j _
        have w := ih U (erase_ssubset hi) (x+(k i).val j)
        rw [ce] at w
        exact w
      have g := avg_fiber_sq (a i) (x+∑ j ∈ U,a j) T v D
      have eq : ∑ j ∈ S, a j = (∑ j ∈ U, a j) + a i := (sum_erase_add _ _ hi).symm
      have eq' : ∏ j ∈ S, p j = p i * ∏ j ∈ U, p j := (mul_prod_erase _ _ hi).symm
      rw [avg_mul] at l
      simp only [add_right_comm x _ (∑ j ∈ U,a j)] at l
      rw [eq,eq',←add_assoc x,mul_left_comm (n.factorial:ℝ),mul_assoc (p i)]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left g (mul_nonneg (by positivity) m)).trans l) (hp.1 i)
    have ns (i : E) (_ : i ∈ univ) :
        0 ≤ p i * (k i).avg (fun y => iterate R f (x+y) n) := by
      apply mul_nonneg (hp.1 i)
      exact (avg_const (k i) 0).symm.le.trans ((k i).avg_le fun _ _ =>
        iterate_nonneg _ _ (fun _ => sq_nonneg _) _ _)
    have c := (sum_le_sum u).trans (sum_le_sum_of_subset_of_nonneg
        (subset_univ S) fun i hi _ => ns i hi)
    rw [sum_const,nsmul_eq_mul,en] at c
    rw [cut,avg_bind,avg_on,Nat.factorial_succ,Nat.cast_mul]
    refine le_trans ?_ c
    exact le_of_eq (by ring)

#print axioms mixed_factor
end Dense50
