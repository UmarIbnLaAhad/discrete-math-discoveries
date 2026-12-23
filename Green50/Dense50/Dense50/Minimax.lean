module
public import Dense50.MixScale
public import Dense50.Endpoint

/-! Mixed input laws in the binary theorem. The conclusion holds for
every selected set S of at least two indices, hence for any minimizing S.
The sum uses all indices, including those outside S. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family

variable {I : Type} [Fintype I] [DecidableEq I]

theorem sum_loss_zero {a : I → Point G} {i : I} (hi : bits (a i) = 0) :
    loss ⊤ (∑ j, a j) = 0 := by
  have u : 0 ≤ loss ⊤ (∑ j, a j) := by
    rw [bits_loss]
    exact mul_nonneg (bits_nonneg _) pos_two.le
  apply u.antisymm'
  have eq := add_sum_erase univ a (mem_univ i)
  rw [←eq,add_eq_plus]
  refine (sub_le_sub_left (Point.ent_plus _ _) _).trans_eq ?_
  change loss ⊤ (a i) = 0
  rw [bits_loss,hi,zero_mul]

theorem mixed_periods :
    ∃ C : ℝ, 0 < C ∧
    ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module (ZMod 2) E],
    ∀ (J : Type) [Fintype J] [DecidableEq J] (a : J → Point E) (S : Finset J),
      2 ≤ S.card → ∀ η : ℝ, 0 < η → ∃ T : Flat E,
      (codim T : ℝ) ≤ C*((∏ i ∈ S, bits (a i))/η^2)^(1/((S.card:ℝ)-1)) ∧
      ∀ v ∈ T, ∀ D : E → Bool, |swing (∑ i, a i) v D| < η := by
  obtain ⟨A,pa,k⟩ := all_powers all_input
  have hl := pos_two
  refine ⟨8*exp 2*A/log 2,by positivity,?_⟩
  intro E _ _ _ _ J _ _ a S hs η he
  obtain ⟨j,r⟩ := Nat.exists_eq_succ_of_ne_zero (show S.card ≠ 0 by omega)
  have e : 1/((S.card:ℝ)-1) = (j:ℝ)⁻¹ := by rw [r,Nat.cast_succ,add_sub_cancel_right,one_div]
  rw [e]
  by_cases hz : ∀ i ∈ S, 0 < bits (a i)
  · exact chosen_law A pa k a hz (by omega) r he
  push Not at hz
  obtain ⟨i,_,g⟩ := hz
  have z := sum_loss_zero (a:=a) (i:=i) (g.antisymm (bits_nonneg _))
  refine ⟨⊤,?_,?_⟩
  · have t := tax_top (⊤ : Flat E)
    rw [tax,sub_self] at t
    rw [(mul_eq_zero.mp t.symm).resolve_right hl.ne']
    have w : 0 ≤ ∏ i ∈ S, bits (a i) := prod_nonneg fun _ _ => bits_nonneg _
    positivity
  intro v hv D
  have b := event_coset (p:=∑ i, a i)
      (fun _ _ _ _ => Submodule.mem_top) hv D
  rw [z,mul_zero] at b
  have f : swing (∑ i, a i) v D = 0 := sq_eq_zero_iff.mp (b.antisymm (sq_nonneg _))
  rwa [f,abs_zero]

#print axioms mixed_periods
end Dense50
