module
public import Dense50.Once
import Mathlib.Tactic.FieldSimp
/-! The contribution of all distinct branches to conditional deficiency. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family

variable {I : Type} [Fintype I] [DecidableEq I] {S : Finset I} {j : ℕ}

theorem branch_factor (P : I → LawFam G) {p : I → ℝ} (hp : Law p)
    (T : Flat G) (S : Finset I) (x : Point G) :
    (S.card.factorial:ℝ)*(∏ i ∈ S,p i)*eachOnce P (residual T) x S ≤
      iterate (cut (combine P hp) T) (residual T) x S.card := by
  let R := cut (combine P hp) T
  let f := residual T
  induction S using Finset.strongInductionOn generalizing x
  next S ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · simp [e,iterate,once_empty]
    obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ne).ne'
    let G' (a : Point G) := (a.fibers T).avg (fun y => iterate R f (x+y) n)
    have u (i : I) (hi : i ∈ S) :
        (n.factorial:ℝ) * (∏ j ∈ S, p j) * eachOnce P f x S ≤
        p i * (P i).avg G' := by
      let U := S.erase i
      have ce : U.card = n := by unfold U; rw [card_erase_of_mem hi,en];rfl
      have m : 0 ≤ (∏ j ∈ U, p j) := prod_nonneg (fun j _ => hp.1 j)
      let C := (n.factorial:ℝ)*(∏ j ∈ U,p j)
      have pc : 0 ≤ C := mul_nonneg (by positivity) m
      have l (a : Point G) : C * eachOnce P f (x+a) U ≤ G' a := by
        have b := mul_le_mul_of_nonneg_left (once_convex P T U x a) pc
        rw [←avg_mul] at b
        refine b.trans ?_
        apply Family.avg_le
        intro j _
        have w := ih U (erase_ssubset hi) (x+(a.fibers T).val j)
        rw [ce] at w
        exact w
      have eq : ∏ j ∈ S, p j = p i * ∏ j ∈ U, p j := (mul_prod_erase _ _ hi).symm
      rw [once_cons _ _ _ hi,eq,mul_left_comm (n.factorial:ℝ),mul_assoc (p i)]
      apply mul_le_mul_of_nonneg_left _ (hp.1 i)
      rw [← avg_mul]
      exact Family.avg_le _ fun _ _ => l _
    have ns (i : I) (_ : i ∈ univ) : 0 ≤ p i * (P i).avg G' := by
      apply mul_nonneg (hp.1 i)
      refine (avg_const _ 0).symm.le.trans ((P i).avg_le ?_)
      intro b _
      unfold G'
      exact (avg_const _ 0).symm.le.trans
        (Family.avg_le _ fun _ _ => iterate_nonneg _ _ (residual_nonneg _) _ _)
    have c := (sum_le_sum u).trans (sum_le_sum_of_subset_of_nonneg
        (subset_univ S) fun i hi _ => ns i hi)
    rw [sum_const,nsmul_eq_mul,en] at c
    rw [en,iterate,cut,avg_bind,combine_avg,Nat.factorial_succ,Nat.cast_mul]
    refine le_trans ?_ c
    unfold f
    exact le_of_eq (by ring)

lemma branch_bound (P : I → LawFam G) {p : I → ℝ} (hp : Law p)
    (T : Flat G) (hs : S.card=j+1) :
    (S.card.factorial:ℝ)*(∏ i ∈ S,p i)*eachOnce P (residual T) 0 S ≤
    h T (foldLaw (cut (combine P hp) T) j) := by
  refine (branch_factor P hp T S 0).trans ?_
  rw [hs,iterate_fold,h]
  apply Family.avg_le
  intro i hi
  rw [zero_add,residual_fits (fits_fold (fits_cut _ _) j i hi)]

omit [DecidableEq G] in
lemma select_family (a : I → LawFam G) (hz : ∀ i ∈ S, 0 < h ⊤ (a i))
    (hj : 1 ≤ j) (hs : S.card = j+1) :
    ∃ p : I → ℝ, ∃ hp : Law p, 0 < h ⊤ (combine a hp) ∧
      0 < (S.card.factorial:ℝ)*(∏ i ∈ S, p i) ∧
      8*(h ⊤ (combine a hp))^(j+1) ≤
        (8*exp 2)^j * ((S.card.factorial:ℝ)*(∏ i ∈ S, p i)) *
          (∏ i ∈ S, h ⊤ (a i)) := by
  let z := ∑ i ∈ S, (h ⊤ (a i))⁻¹
  have pz : 0 < z := sum_pos (fun i hi => inv_pos.mpr (hz i hi))
    (card_pos.mp (by omega))
  let p (i : I) := if i ∈ S then (h ⊤ (a i))⁻¹/z else 0
  have eq (i) (hi : i ∈ S) : p i = (h ⊤ (a i))⁻¹/z := ite_eq_left hi
  have hp : Law p := by
    constructor
    · intro i
      unfold p
      split
      next hi => exact (div_pos (inv_pos.mpr (hz i hi)) pz).le
      · exact le_rfl
    · rw [← sum_subset (subset_univ S) (fun i _ hi => show p i = 0 from ite_eq_right hi)]
      rw [sum_congr rfl eq,← sum_div]
      exact div_self pz.ne'
  have ht : h ⊤ (combine a hp) = (S.card:ℝ) * (1/z) := by
    rw [h,combine_avg]
    change ∑ i, p i*h ⊤ (a i) = _
    rw [←sum_subset (subset_univ S) (fun i _ hi =>
      show p i*h ⊤ (a i) = 0 by simp [p,hi])]
    have f (i) (hi : i ∈ S) : p i*h ⊤ (a i) = 1/z := by
      rw [eq i hi]
      have w := hz i hi
      field_simp
    rw [sum_congr rfl f,sum_const,nsmul_eq_mul]
  have g : (∏ i ∈ S, p i) * (∏ i ∈ S, h ⊤ (a i)) = (1/z)^S.card := by
    rw [←prod_mul_distrib]
    have f (i) (hi : i ∈ S) : p i * h ⊤ (a i) = 1/z := by
      rw [eq i hi]
      have w := hz i hi
      field_simp
    rw [prod_congr rfl f,prod_const]
  have pp : 0 < ∏ i ∈ S, p i :=
    prod_pos fun i hi => by rw [eq i hi]; exact div_pos (inv_pos.mpr (hz i hi)) pz
  have l := pos_two
  have c : 0 < (S.card:ℝ) := by rw [hs]; positivity
  refine ⟨p,hp,by rw [ht]; positivity,by positivity,?_⟩
  rw [ht,mul_assoc _ _ (∏ i ∈ S, h ⊤ (a i)),mul_assoc _ _ (∏ i ∈ S, h ⊤ (a i)),g,hs]
  have v := factorial_control j hj
  rw [Nat.cast_add,Nat.cast_one,mul_pow]
  have k : 0 ≤ 1/z := by positivity
  linarith only [mul_le_mul_of_nonneg_right v (pow_nonneg k (j+1))]

#print axioms branch_bound
#print axioms select_family
end Dense50
