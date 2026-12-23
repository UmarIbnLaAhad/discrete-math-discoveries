module
public import Cubic.Slice
import all Quad.BooleanTop
set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Quad Quad.Ext.Boolean Finset Module
namespace Cubic
variable {J : Type} [LinearOrder J]

def boxSum (p : ambient J → F) (S : Finset J) := coeff (fun T => p (point T)) S

theorem peel (p : ambient J → F) (S : Finset J) (i : J) (hi : i ∉ S) :
    boxSum p (insert i S) = boxSum (diff p (point {i})) S := by
  simp only [boxSum,coeff,sum_powerset_insert hi,←sum_add_distrib]
  refine Finset.sum_congr rfl fun T ht => ?_
  have h : i ∉ T := fun h' => hi (mem_powerset.mp ht h')
  have hneg (u : F) : -u=u := neg_eq_of_add_eq_zero_right (twice _)
  rw [point_insert i T h,diff,sub_eq_add_neg,hneg,add_comm (point T),add_comm]

theorem peel_three (p : ambient J → F) (S : Finset J) (i j k : J)
    (hi : i ∉ insert j (insert k S)) (hj : j ∉ insert k S) (hk : k ∉ S) :
    boxSum p (insert i (insert j (insert k S))) =
      ∑ T ∈ S.powerset, third p (point T) (point {i}) (point {j}) (point {k}) := by
  rw [peel _ _ _ hi,peel _ _ _ hj,peel _ _ _ hk]
  rfl

theorem bit_zero : point (∅ : Finset J) = 0 := by
  funext i
  simp [point]

variable [Fintype J]

theorem above_three {p : ambient J → F} {es : List (Edge J)} (hp : CubicPart p es)
    {S : Finset J} (hs : 3 < S.card) : boxSum p S = 0 := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (S.erase i).card by
    rw [card_erase_of_mem hi]; omega)
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < ((S.erase i).erase j).card by
    rw [card_erase_of_mem hj,card_erase_of_mem hi]; omega)
  let T := ((S.erase i).erase j).erase k
  have non : T.Nonempty := Finset.card_pos.mp (by
    dsimp [T]
    rw [card_erase_of_mem hk,card_erase_of_mem hj,card_erase_of_mem hi]
    omega)
  have hi' : i ∉ insert j (insert k T) := by
    simp only [T,insert_erase hk,insert_erase hj,notMem_erase]
    simp
  have hj' : j ∉ insert k T := by
    simp [T,insert_erase hk]
  have hk' : k ∉ T := notMem_erase _ _
  have he : insert i (insert j (insert k T)) = S := by
    simp only [T,insert_erase hk,insert_erase hj,insert_erase hi]
  rw [←he,peel_three _ _ _ _ _ hi' hj' hk']
  obtain ⟨l,hl⟩ := non
  rw [←insert_erase hl,sum_powerset_insert (notMem_erase _ _)]
  simp only [hp _ _ _ _]
  exact twice _

theorem head_three {p : ambient J → F} {es : List (Edge J)} (hp : CubicPart p es) :
    Head 3 (fun S => p (point S)) (top 3 (fun S => p (point S))) := by
  intro S
  constructor
  · intro h
    rw [top]
    split
    · rfl
    · exact above_three hp (by omega)
  · intro h
    exact ite_eq_right h

theorem ev_coordinates (B : T3 J J) (i j k : J) :
    ev B (point {i}) (point {j}) (point {k}) = B i j k := by
  simp [ev,point,ite_mul,mul_ite]

theorem repeated (es : List (Edge J)) (i j k : J)
    (h : i=j ∨ i=k ∨ j=k) : polar es i j k = 0 := by
  have rep (a b : F) : a+(a+b)=b := by rw [←add_assoc,twice,zero_add]
  rcases h with rfl|rfl|rfl
  · rw [←ev_coordinates (polar es),←poly_part es 0]
    have twiceV (x : ambient J) : x+x = 0 := by funext l; exact twice _
    simp [third,diff,add_assoc,twiceV,sub_eq_add_neg,
      show ∀ v : F, -v=v from fun _ => neg_eq_of_add_eq_zero_right (twice _),rep,twice]
  · rw [(alt_polar es).2,←ev_coordinates (polar es),←poly_part es 0]
    have twiceV (x : ambient J) : x+x = 0 := by funext l; exact twice _
    simp [third,diff,add_assoc,twiceV,sub_eq_add_neg,
      show ∀ v : F, -v=v from fun _ => neg_eq_of_add_eq_zero_right (twice _),rep,twice]
  · exact (alt_polar es).1 i _

theorem top_detects {p : ambient J → F} {es : List (Edge J)} (hp : CubicPart p es)
    (hz : top 3 (fun S => p (point S)) = 0) : polar es = 0 := by
  funext i j k
  by_cases he : i=j ∨ i=k ∨ j=k
  · exact repeated es i j k he
  push Not at he
  obtain ⟨h1,h2,h3⟩ := he
  have hi : i ∉ insert j (insert k (∅ : Finset J)) := by simp [h1,h2]
  have hj : j ∉ insert k (∅ : Finset J) := by simp [h3]
  have hk : k ∉ (∅ : Finset J) := by simp
  have h := congrFun hz (insert i (insert j (insert k ∅)))
  simp only [top,card_insert_of_notMem hi,card_insert_of_notMem hj,card_insert_of_notMem hk,
    card_empty,Pi.zero_apply] at h
  change boxSum p (insert i (insert j (insert k ∅))) = 0 at h
  rw [peel_three _ _ _ _ _ hi hj hk] at h
  simpa [hp _ _ _ _,ev_coordinates] using h

end Cubic
#print axioms Cubic.top_detects
