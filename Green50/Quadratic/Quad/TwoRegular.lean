module

public import Quad.SliceBias

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

open Finset Module
open scoped Classical Pointwise

namespace Quad
namespace TwoRegular

variable {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  {q : V → Dual F U} {B : Family F U V}

private theorem derivative (hq : Polar q B) (h0 : q 0 = 0) (v x : V) (u : U) :
    q (v+x) u + q x u = q v u + B u v x := by
  rw [← hq,h0,LinearMap.zero_apply,add_zero]
  calc
    _ = q (v+x) u + q x u + (q v u + q v u) := by rw [twice,add_zero]
    _ = _ := by abel

/-- Extend each scalar quadratic from the radical of its polar, where
it is linear since the origin is a solution. -/
private theorem extend (hq : Polar q B) (h0 : q 0 = 0) (u : U) :
    ∃ l : Dual F V, ∀ x, B u x = 0 → l x = q x u := by
  let R := LinearMap.ker (B u)
  let f : Dual F R :=
    { toFun := fun x => q x.val u
      map_add' := by
        intro x y
        change q (x.val+y.val) u = q x.val u + q y.val u
        have h := derivative hq h0 x.val y.val u
        rw [LinearMap.mem_ker.mp x.property, LinearMap.zero_apply,add_zero] at h
        rw [← h,add_assoc,twice,add_zero]
      map_smul' := by
        intro a x
        have hb : ∀ c : F, c = 0 ∨ c = 1 := by decide
        rcases hb a with rfl | rfl <;> simp [h0] }
  obtain ⟨l,hl⟩ := f.exists_extend
  refine ⟨l,fun x hx => ?_⟩
  exact DFunLike.congr_fun hl (⟨x,LinearMap.mem_ker.mpr hx⟩ : R)

private def sign (x : F) : ℝ := if x = 0 then 1 else -1

private theorem sign_add (x y : F) : sign (x+y) = sign x * sign y := by
  have hb : ∀ c : F, c = 0 ∨ c = 1 := by decide
  rcases hb x with rfl | rfl <;> rcases hb y with rfl | rfl <;> simp [sign,twice]

variable [Fintype V]

private theorem character (l : Dual F V) :
    (∑ x : V, sign (l x)) = if l = 0 then (Fintype.card V : ℝ) else 0 := by
  by_cases hz : l = 0
  · simp [hz,sign]
  rw [ite_eq_right hz]
  obtain ⟨v,hv⟩ : ∃ v, l v ≠ 0 := by
    by_contra! hn
    exact hz (LinearMap.ext hn)
  have h : (∑ x : V, sign (l (v+x))) = ∑ x, sign (l x) :=
    Equiv.sum_comp (Equiv.addLeft v) (fun x => sign (l x))
  have he : sign (l v) = -1 := ite_eq_right hv
  simp only [map_add,sign_add,he,← mul_sum] at h
  linarith

/-- Differencing a scalar phase bounds its squared sum by the number
of shifts in the radical times the size of the space. -/
private theorem difference_bound (f : V → F) (M : V →ₗ[F] Dual F V)
    (hd : ∀ v, ∃ c : F, ∀ x, f (v+x) + f x = c + M v x) :
    (∑ x, sign (f x))^2 ≤ (Fintype.card V : ℝ) * Fintype.card (LinearMap.ker M) := by
  have hshift (x : V) : (∑ v, sign (f (v+x))) = ∑ v, sign (f v) :=
    Equiv.sum_comp (Equiv.addRight x) (fun y => sign (f y))
  have he : (∑ x, sign (f x))^2 = ∑ v, ∑ x, sign (f (v+x) + f x) := by
    rw [sum_comm]
    simp_rw [sign_add,← sum_mul,hshift,← mul_sum,pow_two]
  have h (v : V) : (∑ x, sign (f (v+x) + f x)) ≤
      if v ∈ LinearMap.ker M then (Fintype.card V : ℝ) else 0 := by
    obtain ⟨c,hc⟩ := hd v
    simp_rw [hc,sign_add,← mul_sum,character,LinearMap.mem_ker]
    split
    · apply mul_le_of_le_one_left (by positivity)
      unfold sign
      split <;> norm_num
    · simp
  rw [he]
  refine (sum_le_sum (fun v _ => h v)).trans_eq ?_
  rw [← Slice.sum_sub (LinearMap.ker M) (fun _ => (Fintype.card V : ℝ)),
    sum_const,card_univ,nsmul_eq_mul,mul_comm]

variable [Fintype U]

private def term (q : V → Dual F U) (v : V) (p : U × U) (x : V) : F :=
  q x p.1 + (q (v+x) p.2 + q x p.2)

private def total (q : V → Dual F U) (v : V) (p : U × U) : ℝ :=
  ∑ x, sign (term q v p x)

/-- The two tests are q(x)=0 and q(v+x)+q(x)=0. Their expanded
character sum vanishes if v is missing from the doubled zero set. -/
private theorem missing {v : V} (hn : v ∉ zeros q + zeros q) :
    ∑ p, total q v p = 0 := by
  unfold total
  rw [sum_comm]
  refine sum_eq_zero (fun x _ => ?_)
  rw [Fintype.sum_prod_type]
  simp only [term,← LinearMap.add_apply (q (v+x)) (q x),sign_add,← mul_sum,← sum_mul]
  rw [character,character]
  by_cases hx : q x = 0
  · have hv : q (v+x) ≠ 0 := by
      intro h
      have hxx : x + x = 0 := by
        rw [← two_smul F x,show (2:F) = 0 by decide,zero_smul]
      exact hn (Set.mem_add.mpr ⟨v+x,h,x,hx,by rw [add_assoc,hxx,add_zero]⟩)
    simp [hx,hv]
  · simp [hx]

omit [Fintype U] in
private theorem diagonal (hq : Polar q B) (h0 : q 0 = 0) {v : V}
    (hv : ∀ w, B w v = 0 → q v w = 0) (w : U) :
    0 ≤ total q v (0,w) := by
  simp only [total,term,map_zero,zero_add,derivative hq h0 v,sign_add,← mul_sum,character]
  by_cases h : B w v = 0
  · simp [h,hv w h,sign]
  · simp [h]

omit [Fintype U] in
private theorem off_diagonal_sq (hq : Polar q B) (h0 : q 0 = 0) (v : V) (u w : U) :
    (total q v (u,w))^2 ≤
      (Fintype.card V : ℝ) * Fintype.card (LinearMap.ker (B u)) := by
  apply difference_bound (term q v (u,w)) (B u)
  intro d
  refine ⟨q d u + B w v d,fun x => ?_⟩
  simp only [term,derivative hq h0 v,map_add (B w v)]
  calc
    _ = (q (d+x) u + q x u) + B w v d + (q v w + q v w) +
        (B w v x + B w v x) := by abel
    _ = _ := by rw [derivative hq h0,twice,twice]; abel

variable [FiniteDimensional F V]

private theorem rank_bound (M : V →ₗ[F] Dual F V)
    (hr : 4 * finrank F U < finrank F (LinearMap.range M)) {a : ℝ}
    (ha : a^2 ≤ (Fintype.card V : ℝ) * Fintype.card (LinearMap.ker M)) :
    0 < (Fintype.card U : ℝ)^2 * a + Fintype.card V := by
  have hn : Fintype.card (LinearMap.ker M) * (Fintype.card U)^4 < Fintype.card V := by
    rw [Module.card_eq_pow_finrank (K:=F) (V:=LinearMap.ker M),
      Module.card_eq_pow_finrank (K:=F) (V:=U),Module.card_eq_pow_finrank (K:=F) (V:=V),
      ZMod.card,← pow_mul,← pow_add]
    apply Nat.pow_lt_pow_right (by decide)
    have h := M.finrank_range_add_finrank_ker
    omega
  have hn' : (Fintype.card (LinearMap.ker M) : ℝ) * (Fintype.card U : ℝ)^4 <
      Fintype.card V := by exact_mod_cast hn
  have hv : (0:ℝ) < Fintype.card V := by positivity
  have hs : ((Fintype.card U : ℝ)^2*a)^2 < (Fintype.card V : ℝ)^2 := by
    calc
      _ = (Fintype.card U : ℝ)^4 * a^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (show (0:ℝ) ≤ (Fintype.card U : ℝ)^4 by positivity)
      _ < _ := by linarith only [mul_lt_mul_of_pos_left hn' hv]
  by_contra! h
  have hle : (Fintype.card V : ℝ) ≤ -((Fintype.card U : ℝ)^2*a) := by linarith only [h]
  have he := pow_le_pow_left₀ hv.le hle 2
  rw [neg_sq] at he
  exact hs.not_ge he

/-- The zero character contributes |V|. Terms from the linear tests
alone are nonnegative. All remaining terms have absolute value less
than |V| / |U|² by the strict rank hypothesis. -/
private theorem hit (hq : Polar q B) (h0 : q 0 = 0)
    (hr : ∀ u : U, u ≠ 0 → 4 * finrank F U < finrank F (LinearMap.range (B u)))
    {v : V} (hv : ∀ w, B w v = 0 → q v w = 0) : v ∈ zeros q + zeros q := by
  by_contra hn
  have hz := missing hn
  let D : ℝ := (Fintype.card U : ℝ)^2
  let N : ℝ := Fintype.card V
  have hp : 0 < N := by unfold N; positivity
  have hd : 0 ≤ D := by unfold D; positivity
  have h (p : U × U) : (if p = 0 then D*N else 0) < D * total q v p + N := by
    by_cases hzero : p = 0
    · subst p
      have he : total q v 0 = N := by simp [total,term,sign,N]
      rw [he,ite_eq_left rfl]
      exact lt_add_of_pos_right _ hp
    rw [ite_eq_right hzero]
    obtain ⟨u,w⟩ := p
    by_cases hu : u = 0
    · subst u
      exact add_pos_of_nonneg_of_pos (mul_nonneg hd (diagonal hq h0 hv w)) hp
    exact rank_bound (B u) (hr u hu) (off_diagonal_sq hq h0 v u w)
  have ht := sum_lt_sum_of_nonempty univ_nonempty (fun p _ => h p)
  rw [sum_ite_eq',ite_eq_left (mem_univ _),sum_add_distrib,← mul_sum,hz,
    mul_zero,zero_add,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,← sq] at ht
  exact lt_irrefl _ ht

end TwoRegular

/-- In the regular case, the common kernel of one extended linear
functional per scalar equation is contained in the double sumset. -/
theorem two_regular {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [FiniteDimensional F U] [FiniteDimensional F V] (q : V → Dual F U) (B : Family F U V)
    (hq : Polar q B) (h0 : q 0 = 0) (hr : ∀ u : U, u ≠ 0 →
      4 * finrank F U < finrank F (LinearMap.range (B u))) :
    ∃ H : Submodule F V, cod H ≤ 2^finrank F U ∧ (H : Set V) ⊆ zeros q + zeros q := by
  let _ : Finite U := Module.finite_of_finite F
  let _ : Finite V := Module.finite_of_finite F
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype V := Fintype.ofFinite V
  choose l hl using (TwoRegular.extend hq h0)
  let M : V →ₗ[F] (U → F) := LinearMap.pi l
  refine ⟨LinearMap.ker M,?_,?_⟩
  · rw [cod,M.quotKerEquivRange.finrank_eq]
    refine (LinearMap.range M).finrank_le.trans_eq ?_
    rw [Module.finrank_pi,Module.card_eq_pow_finrank (K:=F) (V:=U),ZMod.card]
  intro v hv
  refine TwoRegular.hit hq h0 hr (fun w hw => ?_)
  exact (hl w v hw).symm.trans (congrFun (LinearMap.mem_ker.mp hv) w)

end Quad

#print axioms Quad.two_regular
