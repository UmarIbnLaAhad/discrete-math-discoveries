module
public import Quad.Ext
set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Module Finset
namespace Quad.Ext.RankStep
variable {J K : Type} [Fintype J] [LinearOrder J] [Field K]

/-- A diagonal-free sum written on one triangle. -/
theorem triangle {V : Type} [AddCommMonoid V] (f : J → J → V) (h : ∀ i, f i i = 0) :
    (∑ i, ∑ j, if i < j then f i j + f j i else 0) = ∑ i, ∑ j, f i j := by
  let a (i j : J) := if i < j then f i j else 0
  let b (i j : J) := if j < i then f i j else 0
  have ha (i j : J) : (if i < j then f i j + f j i else 0) = a i j + b j i := by
    by_cases e : i < j <;> simp [e,a,b]
  have hb (i j : J) : a i j + b i j = f i j := by
    rcases lt_trichotomy i j with e|e|e
    · simp [a,b,e,e.not_gt]
    · subst j
      simp [a,b,h]
    · simp [a,b,e,e.not_gt]
  simp only [ha,sum_add_distrib]
  rw [sum_comm (f:=fun i j => b j i),← sum_add_distrib]
  simp only [← sum_add_distrib,hb]

def action (M : J → J → K) : (J → K) →ₗ[K] (J → K) := Matrix.toLin' (Matrix.of M)

def pair (M : J → J → K) (v : J → K) : (J → K) →ₗ[K] K where
  toFun w := ∑ i, action M v i * w i
  map_add' w w' := by simp [mul_add,sum_add_distrib]
  map_smul' a w := by simp [mul_left_comm,Finset.mul_sum]

lemma pair_eq (M : J → J → K) (v w : J → K) :
    pair M v w = ∑ i, ∑ j, (M i j * v j) * w i := by
  simp [pair,action,Matrix.mulVec,dotProduct,Finset.sum_mul]

lemma pair_comm (M : J → J → K) (hs : ∀ i j, M i j = M j i) (v w : J → K) :
    pair M v w = pair M w v := by
  rw [pair_eq,pair_eq,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hs j i]
  ring

lemma pair_diag [CharP K 2] (M : J → J → K) (hd : ∀ i, M i i = 0)
    (hs : ∀ i j, M i j = M j i) (v : J → K) : pair M v v = 0 := by
  rw [pair_eq,← triangle (fun i j => M i j * v j * v i) (fun i => by simp [hd])]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  split
  · rw [show M j i * v i * v j = M i j * v j * v i by rw [hs j i]; ring]
    exact CharTwo.add_self_eq_zero _
  · rfl

def Adapted (M : J → J → K) (W : Submodule K (J → K)) : Prop :=
  ∀ v ∈ W, (∀ w ∈ W, pair M v w = 0) → action M v = 0

lemma adapted_top (M : J → J → K) : Adapted M ⊤ := by
  intro v _ hv
  funext i
  have h := hv (Pi.single i 1) (Submodule.mem_top)
  change (action M v) ⬝ᵥ Pi.single i 1 = 0 at h
  simpa only [dotProduct_single,mul_one,Pi.zero_apply] using h

lemma find_pair {M : J → J → K} {W : Submodule K (J → K)} (h : Adapted M W)
    (hr : cod W < rankMat M) :
    ∃ v ∈ W, ∃ w ∈ W, pair M v w ≠ 0 := by
  by_contra! hn
  have sub : W ≤ LinearMap.ker (action M) := fun x hx => h x hx (hn x hx)
  have h₁ := Submodule.finrank_mono sub
  have h₂ := (action M).finrank_range_add_finrank_ker
  have h₃ := W.finrank_quotient_add_finrank
  change finrank K ((J → K) ⧸ W) < finrank K (LinearMap.range (action M)) at hr
  omega

def rest (M : J → J → K) (W : Submodule K (J → K)) (v w : J → K) :=
  W ⊓ LinearMap.ker (pair M v) ⊓ LinearMap.ker (pair M w)

omit [LinearOrder J] in
private theorem cod_one (W : Submodule K (J → K)) (f : (J → K) →ₗ[K] K) :
    cod (W ⊓ LinearMap.ker f) ≤ cod W + 1 := by
  have h₁ := W.finrank_sup_add_finrank_inf_eq (LinearMap.ker f)
  have h₂ := (W ⊔ LinearMap.ker f).finrank_le
  have h₃ := f.finrank_range_add_finrank_ker
  have h₄ := (LinearMap.range f).finrank_le
  rw [finrank_self] at h₄
  have h₅ := W.finrank_quotient_add_finrank
  have h₆ := (W ⊓ LinearMap.ker f).finrank_quotient_add_finrank
  unfold cod
  omega

theorem rest_cod (M : J → J → K) (W : Submodule K (J → K)) (v w : J → K) :
    cod (rest M W v w) ≤ cod W + 2 :=
  (cod_one _ _).trans (Nat.add_le_add_right (cod_one W _) 1)

/-- Removing a nondegenerate pair creates no new ambient radical. -/
theorem adapted_rest [CharP K 2] {M : J → J → K} {W : Submodule K (J → K)}
    (hd : ∀ i, M i i = 0) (hs : ∀ i j, M i j = M j i) (h : Adapted M W)
    {v w : J → K} (hv : v ∈ W) (hw : w ∈ W) (ne : pair M v w ≠ 0) :
    Adapted M (rest M W v w) := by
  intro x hx hzero
  have hxv : pair M x v = 0 := (pair_comm M hs x v).trans hx.1.2
  have hxw : pair M x w = 0 := (pair_comm M hs x w).trans hx.2
  apply h x hx.1.1
  intro y hy
  let a := pair M v y / pair M v w
  let b := pair M w y / pair M v w
  let z := y - a • w - b • v
  have ha : a * pair M v w = pair M v y := div_mul_cancel₀ _ ne
  have hb : b * pair M w v = pair M w y := by
    rw [pair_comm M hs w v]
    exact div_mul_cancel₀ _ ne
  have hz : z ∈ rest M W v w := by
    refine ⟨⟨W.sub_mem (W.sub_mem hy (W.smul_mem _ hw)) (W.smul_mem _ hv),?_⟩,?_⟩
    · change pair M v z = 0
      simp only [z,map_sub,map_smul,smul_eq_mul,pair_diag M hd hs,ha,mul_zero,sub_self]
    · change pair M w z = 0
      simp only [z,map_sub,map_smul,smul_eq_mul,pair_diag M hd hs,hb,mul_zero,sub_zero,sub_self]
  have hh := hzero z hz
  simpa only [z,map_sub,map_smul,hxv,hxw,smul_zero,sub_zero] using hh

end Quad.Ext.RankStep

#print axioms Quad.Ext.RankStep.adapted_rest

