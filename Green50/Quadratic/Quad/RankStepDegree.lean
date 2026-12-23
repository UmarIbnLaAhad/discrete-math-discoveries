module
public import Quad.ExtBasic
public import Quad.RankStepCartan
set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Module Finset
namespace Quad.Ext.RankStep
variable {J K : Type} [Fintype J] [LinearOrder J] [Field K]

/-- Level l means that every l-fold contraction in the indicated directions
kills the vector. At level zero the vector itself must vanish. -/
def Level (W : Submodule K (J → K)) : ℕ → E J K → Prop
  | 0, z => z = 0
  | l+1, z => ∀ v ∈ W, Level W l (contract v z)

variable {W L : Submodule K (J → K)} {l : ℕ} {z z' : E J K}

lemma level_add (h : Level W l z) (h' : Level W l z') : Level W l (z+z') := by
  induction l generalizing z z' with
  | zero => simp only [Level] at *; rw [h,h',add_zero]
  | succ l ih =>
    rw [Level] at h h' ⊢
    intro v hv
    rw [map_add]
    exact ih (h v hv) (h' v hv)

lemma level_restrict (h : Level W l z) (sub : L ≤ W) : Level L l z := by
  induction l generalizing z with
  | zero => exact h
  | succ l ih =>
    rw [Level] at h ⊢
    exact fun v hv => ih (h v (sub hv))

private theorem contract_zero (hz : small 0 z) (v : J → K) : contract v z = 0 := by
  rw [contract_apply]
  refine sum_eq_zero fun i _ => ?_
  have h : down i z = 0 := by
    funext S
    unfold down
    split
    · rfl
    · rename_i h
      exact hz _ (by rw [card_insert_of_notMem h]; omega)
  rw [h,smul_zero]

private theorem contract_small (hz : small (l+1) z) (v : J → K) : small l (contract v z) := by
  intro S hs
  rw [contract_apply]
  simp only [E,Finset.sum_apply,Pi.smul_apply]
  refine sum_eq_zero fun i _ => ?_
  unfold down
  split
  · exact smul_zero _
  · rename_i h
    rw [hz _ (by rw [card_insert_of_notMem h]; omega),smul_zero]

theorem level_of_small (hz : small l z) (W : Submodule K (J → K)) :
    Level W (l+1) z := by
  induction l generalizing z with
  | zero =>
    rw [Level]
    exact fun v _ => contract_zero hz v
  | succ l ih =>
    rw [Level]
    exact fun v _ => ih (contract_small hz v)

variable [CharP K 2] {M : J → J → K}

omit [Fintype J] [LinearOrder J] in
private lemma plus_zero_eq {a b : E J K} (h : a+b=0) : a=b :=
  add_right_cancel (h.trans (plus_self b).symm)

theorem level_wedge (h : Level L l z) {v : J → K} (hv : ∀ x ∈ L, pair M v x = 0) :
    Level L l (wedge (action M v) z) := by
  induction l generalizing z with
  | zero =>
    rw [Level] at h ⊢
    rw [h,map_zero]
  | succ l ih =>
    rw [Level] at h ⊢
    intro x hx
    have e := cartan_vector M v x z
    rw [hv x hx,zero_smul] at e
    rw [plus_zero_eq e]
    exact ih (h x hx)

/-- A new cycle in the same homology class up to a nonzero scalar.
The degree relative to the remaining perpendicular directions drops by one. -/
theorem lower_level (hd : ∀ i, M i i = 0) (hs : ∀ i j, M i j = M j i)
    (hz : Level W (l+1) z) (cycle : step M z = 0)
    (nonbd : ¬ ∃ y, step M y = z)
    {v w : J → K} (hv : v ∈ W) (hw : w ∈ W) (ne : pair M v w ≠ 0) :
    ∃ y, Level (rest M W v w) l y ∧ step M y = 0 ∧ ¬ ∃ q, step M q = y := by
  let u := contract w (contract v z)
  let y := wedge (action M w) (contract v z) + wedge (action M v) (contract w z)
  have he : y = step M u + (pair M v w) • z := by
    have h := cartan M hd hs v z
    rw [cycle,map_zero,zero_add] at h
    have h' := cartan M hd hs w (contract v z)
    rw [h] at h'
    unfold y u
    rw [← h',add_comm _ (step M _),add_assoc,cartan_vector]
  refine ⟨y,?_,?_,?_⟩
  · have sub : rest M W v w ≤ W := fun _ hx => hx.1.1
    rw [Level] at hz
    exact level_add (level_wedge (level_restrict (hz v hv) sub) (fun _ hx => hx.2))
      (level_wedge (level_restrict (hz w hw) sub) (fun _ hx => hx.1.2))
  · rw [he,step_add,step_sq,step_smul,cycle,smul_zero,add_zero]
  · rintro ⟨q,hq⟩
    apply nonbd
    refine ⟨(pair M v w)⁻¹ • (u+q),?_⟩
    rw [step_smul,step_add,hq,he,← add_assoc,plus_self,zero_add,inv_smul_smul₀ ne]

end Quad.Ext.RankStep

#print axioms Quad.Ext.RankStep.lower_level

