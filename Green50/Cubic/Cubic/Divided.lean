module
public import Cubic.Edges

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Finset Quad Quad.Ext Quad.Ext.RankStep
namespace Cubic
variable {J : Type} [LinearOrder J]

def unitForm : E J F := Pi.single ∅ 1

/-- Degree 3r part of the exterior product of (1 + m) over cubic monomials m.
Repeated monomials are allowed and their coefficients are read modulo two. -/
def power : List (Edge J) → ℕ → E J F
  | _, 0 => unitForm
  | [], _+1 => 0
  | e :: es, r+1 => power es (r+1) + atom e (power es r)

theorem power_small (es : List (Edge J)) (r : ℕ) :
    small (3*r) (power es r) := by
  have unit : small 0 (unitForm (J:=J)) := by
    intro s hs
    rw [unitForm,Pi.single_eq_of_ne (show s ≠ ∅ by
      rintro rfl
      simp at hs)]
  induction es generalizing r with
  | nil =>
    cases r with
    | zero => exact unit
    | succ r => exact fun _ _ => rfl
  | cons e es ih =>
    cases r with
    | zero => exact unit
    | succ r =>
      intro s hs
      rw [power, Pi.add_apply, ih (r+1) s hs, atom_small e (ih r) s (by omega), add_zero]

theorem power_above (es : List (Edge J)) (r : ℕ) (hr : es.length < r) :
    power es r = 0 := by
  induction es generalizing r with
  | nil =>
    cases r with
    | zero => omega
    | succ r => rfl
  | cons e es ih =>
    rw [List.length_cons] at hr
    cases r with
    | zero => omega
    | succ r =>
      rw [power,ih _ (by omega),ih _ (by omega),atom_zero,add_zero]

variable [Fintype J]

theorem unit_contract (v : J → F) : contract v unitForm = 0 := by
  rw [contract_apply]
  refine sum_eq_zero fun i _ => ?_
  have h : down i unitForm = 0 := by
    funext s
    simp [down,unitForm]
  rw [h,smul_zero]

theorem power_contract (es : List (Edge J)) (i : J) (r : ℕ) :
    contract (dir i) (power es (r+1)) = step (polar es i) (power es r) := by
  induction es generalizing r with
  | nil =>
    simp [power,polar,step]
  | cons e es ih =>
    have de (x : E J F) : contract (dir i) (atom e x) =
        step (link e i) x + atom e (contract (dir i) x) := by
      rw [← cartan_atom,add_assoc,plus_self,add_zero]
    rw [power, map_add, de, ih r, polar, Pi.add_apply, step_add_matrix]
    cases r with
    | zero =>
      simp only [power,unit_contract,atom_zero,add_zero]
      rw [add_comm]
    | succ r =>
      have he : power (e::es) (r+1) = power es (r+1) + atom e (power es r) := rfl
      rw [ih r,← step_atom,he,step_add,step_add,link_atom,add_zero]
      abel

end Cubic
#print axioms Cubic.power_contract
