module
public import Quad.RankStepLinear
set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section
open Module Finset
namespace Quad.Ext.RankStep
variable {J K : Type} [Fintype J] [LinearOrder J] [Field K]

/-- Exterior multiplication by a coordinate, as a linear operator. -/
def raise (i : J) : E J K →ₗ[K] E J K where
  toFun z := up i z
  map_add' z w := by
    funext S
    by_cases h : i ∈ S <;> simp [up,h]
  map_smul' c z := by
    funext S
    by_cases h : i ∈ S <;> simp [up,h]

def lower (i : J) : E J K →ₗ[K] E J K where
  toFun z := down i z
  map_add' z w := by
    funext S
    by_cases h : i ∈ S <;> simp [down,h]
  map_smul' c z := by
    funext S
    by_cases h : i ∈ S <;> simp [down,h]

def contract (v : J → K) : E J K →ₗ[K] E J K :=
  ∑ i, v i • lower i

def wedge (u : J → K) : E J K →ₗ[K] E J K :=
  ∑ i, u i • raise i

lemma contract_apply (v : J → K) (z : E J K) :
    contract v z = ∑ i, v i • down i z := by
  rw [contract,LinearMap.sum_apply]
  rfl

lemma wedge_apply (u : J → K) (z : E J K) :
    wedge u z = ∑ i, u i • up i z := by
  rw [wedge,LinearMap.sum_apply]
  rfl

variable [CharP K 2]

omit [Fintype J] [LinearOrder J] in
lemma plus_self (z : E J K) : z+z=0 := by
  funext S
  exact CharTwo.add_self_eq_zero _

omit [Fintype J] in
private lemma coordinate (i j : J) (z : E J K) :
    down j (up i z) + up i (down j z) = if j=i then z else 0 := by
  by_cases e : j=i
  · subst j
    rw [ite_eq_left rfl]
    funext S
    by_cases h : i ∈ S
    · simp [down,up,h,insert_erase h]
    · simp [down,up,h,erase_insert h]
  · rw [ite_eq_right e]
    have h : down j (up i z) = up i (down j z) := by
      funext S
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp [up,down,hi,hj,e,Ne.symm e,erase_insert_of_ne e]
    rw [h,plus_self]

lemma contract_up (v : J → K) (i : J) (z : E J K) :
    contract v (up i z) + up i (contract v z) = v i • z := by
  change contract v (up i z) + raise i (contract v z) = _
  rw [contract_apply,contract_apply,map_sum,← sum_add_distrib]
  have f (j : J) :
      v j • down j (up i z) + raise i (v j • down j z) =
      if j=i then v j • z else 0 := by
    rw [map_smul,← smul_add]
    change v j • (down j (up i z) + up i (down j z)) = _
    rw [coordinate]
    split <;> simp
  simp only [f,Fintype.sum_ite_eq']

/-- Contraction and exterior multiplication by the covector Mv
anticommute up to the scalar B(v,w). -/
theorem cartan_vector (M : J → J → K) (v w : J → K) (z : E J K) :
    contract w (wedge (action M v) z) + wedge (action M v) (contract w z) =
      (pair M v w) • z := by
  rw [wedge_apply,wedge_apply,map_sum,← sum_add_distrib]
  change _ = (∑ i, action M v i * w i) • z
  rw [Finset.sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,← smul_add,contract_up,mul_smul]

private lemma contract_up2 (v : J → K) (i j : J) (z : E J K) :
    contract v (up i (up j z)) + up i (up j (contract v z)) =
      v i • up j z + v j • up i z := by
  have h₁ := contract_up v i (up j z)
  have h₂ := congrArg (raise i) (contract_up v j z)
  rw [map_add,map_smul] at h₂
  change up i (contract v (up j z)) + up i (up j (contract v z)) = v j • up i z at h₂
  rw [← h₁,← h₂,← add_assoc,add_assoc (contract v _),plus_self,add_zero]

/-- The Cartan identity for the alternating matrix. -/
theorem cartan (M : J → J → K) (hd : ∀ i, M i i = 0) (hs : ∀ i j, M i j = M j i)
    (v : J → K) (z : E J K) :
    contract v (step M z) + step M (contract v z) = wedge (action M v) z := by
  let f (i j : J) := (M i j * v j) • up i z
  have hf (i) : f i i = 0 := by simp [f,hd]
  have he : wedge (action M v) z = ∑ i, ∑ j, f i j := by
    rw [wedge_apply]
    apply sum_congr rfl
    intro i _
    change (∑ j, M i j * v j) • up i z = _
    exact Finset.sum_smul
  rw [he,← triangle f hf,step,step,map_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [map_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : i < j
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,map_smul,← smul_add,contract_up2,
      smul_add,smul_smul,smul_smul]
    unfold f
    rw [hs j i,add_comm]
  · simp [h]

end Quad.Ext.RankStep

#print axioms Quad.Ext.RankStep.cartan
#print axioms Quad.Ext.RankStep.cartan_vector

