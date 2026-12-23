module
public import Dense50.Target
public import Dense50.Mean
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finiteness
/-! Total variation for all convolution powers and all finite laws. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

def bits {E : Type} [Fintype E] (p : Point E) :=
  (log (Fintype.card E) - p.ent) / log 2

abbrev codim (T : Flat G) := Module.finrank (ZMod 2) (G ⧸ T)

lemma pos_two : 0 < log 2 := Real.log_pos (by norm_num)

omit [DecidableEq G] in
lemma cap_top (G : Type) [AddCommGroup G] [Fintype G] [Module (ZMod 2) G] :
    cap (⊤ : Flat G) = log (Fintype.card G) := by
  let e : (⊤ : Flat G) ≃ G :=
    ⟨Subtype.val,fun y => ⟨y,Submodule.mem_top⟩,fun _ => rfl,fun _ => rfl⟩
  rw [cap,Fintype.card_congr e]

omit [DecidableEq G] in
theorem tax_top (T : Flat G) :
    tax ⊤ T = (codim T : ℝ) * log 2 := by
  rw [← cap_map (show T ≤ ⊤ from le_top),Submodule.map_top,LinearMap.range_eq_top.mpr T.mkQ_surjective,
      cap_top,Module.card_eq_pow_finrank (K := ZMod 2) (V := G ⧸ T), ZMod.card,Nat.cast_pow,Real.log_pow]
  norm_num [codim]

omit [DecidableEq G] in
lemma bits_loss (p : Point G) : loss ⊤ p = bits p * log 2 := by
  rw [loss,cap_top,bits,div_mul_cancel₀ _ pos_two.ne']

omit [DecidableEq G] [AddCommGroup G] [Module (ZMod 2) G] in
theorem bits_nonneg (p : Point G) : 0 ≤ bits p :=
  div_nonneg (sub_nonneg.mpr (H_le_card p.law)) pos_two.le

def PeriodBound (j : ℕ) (s C : ℝ) :=
  ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module (ZMod 2) E],
    ∀ (p : Point E) (η : ℝ), 0 < η → ∃ T : Flat E,
      (codim T : ℝ) ≤ bits p * (1+C*bits p/η^2)^s ∧
      ∀ v ∈ T, ∀ A : E → Bool, |swing (conv p j) v A| < η

theorem periods_of_scale {j : ℕ} {s D : ℝ} (a : ResultAt j s D) :
    PeriodBound j s (4*D*log 2) := by
  intro E _ _ _ _ p η hη
  have h : Fits (Family.pure p) ⊤ := pure_fit (fun _ _ _ _ => Submodule.mem_top)
  obtain ⟨T,_,c,b⟩ := a E ⊤ _ h (η^2/4) (by positivity)
  have hp : Dense50.h ⊤ (Family.pure p) = bits p * log 2 := by
    rw [Dense50.h,Family.avg_pure,bits_loss]
  rw [tax_top,hp,show D * (bits p * log 2)/(η^2/4) =
    4*D*log 2*bits p/η^2 by ring,mul_right_comm (bits p) (log 2)] at c
  refine ⟨T,le_of_mul_le_mul_right c pos_two,?_⟩
  intro v hv A
  have z := tv_est p T j hv A
  apply lt_of_not_ge
  intro ge
  have eq := sq_le_sq.mpr (by rwa [abs_of_pos hη] : |η| ≤ |swing (conv p j) v A|)
  linarith only [eq,z,b]

/-- For a small initial deficit, no quotient restriction is needed. -/
theorem tiny {p : Point G} (small : 4*(bits p*log 2) < 1)
    (j : ℕ) (v : G) (A : G → Bool) : |swing (conv p j) v A| < 1 := by
  have d : loss ⊤ (conv p j) ≤ loss ⊤ p := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (sub_le_sub_left (Point.ent_plus _ _) _).trans ih
  have e := event_coset (show (conv p j).within ⊤ from fun _ _ _ _ => Submodule.mem_top)
    (show v ∈ (⊤ : Flat G) from Submodule.mem_top) A
  rw [bits_loss p] at d
  apply lt_of_not_ge
  intro ge
  have eq := sq_le_sq.mpr (by rwa [abs_one] : |(1:ℝ)| ≤ |swing (conv p j) v A|)
  linarith only [eq,d,small,e]

#print axioms periods_of_scale
end Dense50
