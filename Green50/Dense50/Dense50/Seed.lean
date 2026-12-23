module
public import Dense50.Weak
public import Dense50.Marton
/-! Discharge the sole external input to the first contraction. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

theorem seed (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Module (ZMod 2) G] : Input G := by
  intro S p u
  obtain ⟨U,b,c⟩ := MartonBridge.unconditional p.p p.law
  have q := MartonBridge.quotient_meet_le p.law S U u
  let W : Flat G := U ⊓ S
  have hb := q.trans b
  change (p.proj W).ent ≤ 12 * ((p.plus p).ent - p.ent) at hb
  change cap U - p.ent ≤ 12 * ((p.plus p).ent - p.ent) at c
  have g : cap W ≤ cap U := sub_nonneg.mp (cost_nonneg (show W ≤ U from inf_le_left))
  have e := MartonBridge.entropy_le_quotient_add_card p.law W
  have r := MartonBridge.sum_entropy_le p.law S u
  change (p.plus p).ent ≤ cap S at r
  change p.ent ≤ (p.proj W).ent + cap W at e
  have k : cap S - cap W ≤ 13*(cap S - p.ent) := by linarith only [e,r,hb]
  refine ⟨W,inf_le_right,?_⟩
  rw [profile,Family.avg_pure]
  unfold tax loss
  linarith only [hb,k,c,g]

#print axioms seed
end Dense50
