module

public import Dense50.MartonFinite
public import Dense50.MartonMeasure
public import PFR.EntropyPFR
public import Mathlib.MeasureTheory.Constructions.SubmoduleQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Entropic Marton on a finite law in a support coset, via PFR. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open scoped Classical
open MeasureTheory
open Sharp.FB Finset Real

namespace Dense50

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

namespace MartonBridge
omit [DecidableEq G] in
private theorem projected {Ω : Type} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] [MeasurableSpace G] [MeasurableSingletonClass G]
    (X : Ω → G) (hx : Measurable X) :
    ∃ U : Submodule (ZMod 2) G,
      ProbabilityTheory.entropy (U.mkQ ∘ X) volume ≤ 12 * rdist X X volume volume ∧
      Real.log (Fintype.card U) - ProbabilityTheory.entropy X volume ≤
      12 * rdist X X volume volume := by
  let r : refPackage Ω Ω G := {
    X₀₁ := X
    X₀₂ := X
    hmeas1 := hx
    hmeas2 := hx
    η := 1/9
    hη := by norm_num
    hη' := by norm_num }
  obtain ⟨U,Ω',mΩ',Y,hΩ',hy,hu,_,b,_⟩ := entropic_PFR_conjecture r rfl
  have a : ProbabilityTheory.entropy (U.mkQ ∘ X) volume ≤ 2 * rdist X Y volume volume :=
    ent_of_proj_le hx hy (H := U.toAddSubgroup) (Set.toFinite _) hu
  change rdist X Y volume volume ≤ 6 * rdist X X volume volume at b
  have e : ProbabilityTheory.entropy Y volume = Real.log (Fintype.card U) := by
    rw [hu.entropy_eq' (Set.toFinite _) hy,← Nat.card_coe_set_eq]
    change Real.log (Nat.card U) = _
    rw [Nat.card_eq_fintype_card]
  have k : |ProbabilityTheory.entropy X volume - ProbabilityTheory.entropy Y volume| ≤
      2 * rdist X Y volume volume := diff_ent_le_rdist hx hy
  exact ⟨U,by linarith only [a,b],by linarith only [(abs_le.mp k).1,e,b]⟩

theorem unconditional (p : G → ℝ) (hp : Law p) :
    ∃ U : Submodule (ZMod 2) G,
      H (push (fun x => (Submodule.Quotient.mk x : G ⧸ U)) p) ≤
        12 * (H (push (fun z : G × G => z.1+z.2) (independent p p)) - H p) ∧
      Real.log (Fintype.card U) - H p ≤
        12 * (H (push (fun z : G × G => z.1+z.2) (independent p p)) - H p) := by
  let : MeasurableSpace G := ⊤
  obtain ⟨μ,hμ,mp⟩ := realise hp
  obtain ⟨U,b,c⟩ := projected (mΩ := .mk μ) (G := G) (id : G → G) measurable_id
  change ProbabilityTheory.entropy (fun x => (Submodule.Quotient.mk x : G ⧸ U)) μ ≤
    12 * rdist id id μ μ at b
  rw [law_entropy mp _,law_rdist mp mp id id,push_id'] at b
  simp only [id_eq] at b
  change Real.log (Fintype.card U) - ProbabilityTheory.entropy (id : G → G) μ ≤
    12 * rdist id id μ μ at c
  rw [law_entropy mp _,law_rdist mp mp id id,push_id'] at c
  simp only [id_eq] at c
  exact ⟨U,by linarith only [b],by linarith only [c]⟩

end MartonBridge

#print axioms MartonBridge.unconditional
end Dense50
