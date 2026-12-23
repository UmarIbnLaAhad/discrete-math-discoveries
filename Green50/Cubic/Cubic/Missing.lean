module
public import Cubic.Moments
import all Quad.Boolean

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Quad Quad.Ext Quad.Ext.Boolean Finset Module
open scoped Pointwise

namespace Cubic
variable {J : Type} [Fintype J] [LinearOrder J]

def support (p : ambient J → F) : Set (ambient J) := {x | p x = 1}

def symbol (p : ambient J → F) : E J F :=
  top 3 (fun s => p (Boolean.point s))

def obstruction (es : List (Edge J)) (p : ambient J → F) :
    ambient J →ₗ[F] E J F where
  toFun v := ∑ i, v i • step (polar es i) (symbol p)
  map_add' v w := by simp [add_smul,sum_add_distrib]
  map_smul' c v := by simp [mul_smul,Finset.smul_sum]

theorem obstruction_eval (es : List (Edge J)) (p : ambient J → F) (v : ambient J) :
    obstruction es p v = step (matrix (polar es) v) (symbol p) := by
  have he : matrix (polar es) v = ∑ i, v i • polar es i := by
    funext j k
    simp [matrix,Finset.sum_apply]
  rw [he]
  change _ = Boolean.by_matrix (symbol p) _
  rw [map_sum]
  simp only [map_smul]
  rfl

omit [Fintype J] [LinearOrder J] in
theorem third_diff (p : ambient J → F) (v x y : ambient J) :
    diff p v (x+y) + diff p v x + diff p v y + diff p v 0 = third p 0 v y x := by
  have neg (t : F) : -t = t := neg_eq_of_add_eq_zero_right (twice _)
  change _ = (diff p v (0+x+y) - diff p v (0+x)) - (diff p v (0+y) - diff p v 0)
  rw [zero_add,zero_add,sub_eq_add_neg,neg,sub_eq_add_neg,neg,sub_eq_add_neg,neg,add_assoc]

theorem diff_matrix {p : ambient J → F} {es : List (Edge J)}
    (hp : CubicPart p es) (v x y : ambient J) :
    diff p v (x+y) + diff p v x + diff p v y + diff p v 0 =
    ∑ i, ∑ j, x i * y j * matrix (polar es) v i j := by
  rw [add_comm x y, add_right_comm (diff p v (y+x)) (diff p v x) (diff p v y),
    third_diff,hp,ev]
  simp only [matrix,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

theorem missing_killed {p : ambient J → F} {es : List (Edge J)}
    (hp : CubicPart p es) {v : ambient J} (hv : v ∉ support p + support p) :
    obstruction es p v = 0 := by
  let M := matrix (polar es) v
  have hdiag (j : J) : M j j = 0 := by simp [M,matrix,(alt_polar es).1]
  have hsym (i j : J) : M i j = M j i := by
    unfold M matrix
    exact sum_congr rfl fun l _ => by rw [(alt_polar es).2 l i j]
  have hvan (x : ambient J) : (1+diff p v x) * p x = 0 := by
    rcases (show ∀ t : F, t=0 ∨ t=1 by decide) (p x) with hx|hx
    · simp [hx]
    have hn : p (x+v) ≠ 1 := by
      intro h
      have hx2 : x+x=0 := by funext i; exact twice _
      exact hv (Set.mem_add.mpr ⟨x,hx,x+v,h, by rw [←add_assoc,hx2,zero_add]⟩)
    have hy : p (x+v) = 0 := ((show ∀ t : F, t=0 ∨ t=1 by decide) _).resolve_right hn
    rw [diff,hx,hy,zero_sub,add_neg_cancel,zero_mul]
  have ht := ((head_three hp).quad M hdiag hsym (diff p v) (diff_matrix hp v)).eq_top
  rw [obstruction_eval]
  change step M (symbol p) = 0
  rw [symbol,←ht]
  funext s
  simp [top,coeff,hvan]

theorem symbol_rect {p : ambient J → F} {es : List (Edge J)}
    (hp : CubicPart p es) (ho : obstruction es p = 0) :
    ∃ H : Submodule F (ambient J), cod H ≤ 18 ∧ Rect (polar es) H H H := by
  by_cases hz : symbol p = 0
  · refine ⟨⊤,by simp [cod,Submodule.finrank_quotient],?_⟩
    rw [top_detects hp hz]
    intro u _ x _ y _
    simp [ev]
  have killed (i : J) : step (polar es i) (symbol p) = 0 := by
    have hh := LinearMap.congr_fun ho (Pi.single i 1)
    change (∑ j, (Pi.single i (1:F) : J → F) j • step (polar es j) (symbol p)) = 0 at hh
    simpa [Pi.single_apply] using hh
  have hc : bad 3 (universal (polar es)) := by
    refine ⟨fun s => MvPolynomial.C (symbol p s),?_,
      Boolean.universal_cycle (polar es) _ killed,Boolean.not_boundary (polar es) _ hz⟩
    intro s hs
    change (MvPolynomial.C (symbol p s) : MvPolynomial J F) = 0
    rw [symbol,top_small 3 _ s hs,map_zero]
  obtain ⟨K,iK,aK,cK,pK,S,W,hh,hr⟩ := of_bad _ (alt_polar es) hc
  obtain ⟨A,V,hb,he⟩ := descend_rect (polar es) S W hr
  refine ⟨A ⊓ V,?_,?_⟩
  · have := cod_inf A V
    omega
  · intro u hu x hx y hy
    exact he u hu.1 x hx.2 y hy.2

end Cubic
#print axioms Cubic.missing_killed
#print axioms Cubic.symbol_rect
