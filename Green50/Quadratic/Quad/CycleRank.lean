module
public import Quad.Monomial
public import Quad.CycleForms

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public noncomputable section
open Finset Module
namespace Quad.Cycle
variable {r t : ℕ}

def coefficient (lab : Labels r t) (T : Blocks r t) :
    (Blocks r (2*t+1) → F) →ₗ[F] Domain r t where
  toFun a J i := if edges lab J i = T.val then a J else 0
  map_add' a b := by
    funext J i
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' c a := by
    funext J i
    simp only [RingHom.id_apply,Pi.smul_apply]
    split <;> simp

theorem expansion (lab : Labels r t) (a : Blocks r (2*t+1) → F) (x : Vec r) :
    testVec lab a x = ∑ T, mono x T.val • coefficient lab T a := by
  funext J i
  let S : Blocks r t := ⟨edges lab J i, edges_card lab J i⟩
  unfold Domain
  rw [Finset.sum_apply,Finset.sum_apply]
  rw [sum_eq_single S]
  · change a J * mono x S.val = mono x S.val * (if edges lab J i = S.val then a J else 0)
    rw [ite_eq_left (show edges lab J i = S.val by rfl), mul_comm]
  · intro T _ hT
    have hne : edges lab J i ≠ T.val := fun he => hT (Subtype.ext he.symm)
    change mono x T.val * (if edges lab J i = T.val then a J else 0) = 0
    rw [ite_eq_right hne,mul_zero]
  · simp

def blockMap (lab : Labels r t) (H : Submodule F (Domain r t)) :
    (Blocks r (2*t+1) → F) →ₗ[F] (Blocks r t → (Domain r t ⧸ H)) :=
  LinearMap.pi (fun T => H.mkQ.comp (coefficient lab T))

/-- A linear subspace in the double sum determines an injection from the
coefficient space for all long monomials into copies of its projection quotient. -/
theorem blockMap_injective (ht : 1 ≤ t) (lab : Labels r t)
    (D : Submodule F (Domain r t × Vec r)) (hD : (D : Set _) ⊆ doubleGraph lab) :
    Function.Injective (blockMap lab (D.map (LinearMap.fst F _ _))) := by
  let H := D.map (LinearMap.fst F _ _)
  rw [← LinearMap.ker_eq_bot,eq_bot_iff]
  intro a ha
  have hzero : blockMap lab H a = 0 := ha
  have hpoint (T : Blocks r t) : ∃ b : Vec r, (coefficient lab T a, b) ∈ D := by
    have hq : H.mkQ (coefficient lab T a) = 0 := congrFun hzero T
    have hm : coefficient lab T a ∈ H := (Submodule.Quotient.mk_eq_zero H).mp hq
    obtain ⟨⟨v,w⟩,hd,he⟩ := hm
    change v = coefficient lab T a at he
    subst v
    exact ⟨w,hd⟩
  choose b hb using hpoint
  change a = 0
  refine mono_separate ht a b ?_
  intro x
  have hm : (testVec lab a x, ∑ T, mono x T.val • b T) ∈ D := by
    have h := D.sum_mem (t:=univ) fun T _ => D.smul_mem (mono x T.val) (hb T)
    rw [expansion]
    convert h using 1
    apply Prod.ext
    · simp only [Prod.fst_sum,Prod.smul_fst]
    · simp only [Prod.snd_sum,Prod.smul_snd]
  obtain ⟨z,w,he⟩ := hD hm
  have hp := (congrArg Prod.fst he).symm
  have hs := congrArg Prod.snd he
  change (∑ T, mono x T.val • b T) = Q lab z + Q lab w at hs
  rw [hs]
  exact (test_pair ht lab a x z w hp).symm

theorem block_bound (ht : 1 ≤ t) (lab : Labels r t)
    (D : Submodule F (Domain r t × Vec r)) (hD : (D : Set _) ⊆ doubleGraph lab) :
    r.choose (2*t+1) ≤ r.choose t * finrank F (Domain r t ⧸ D.map (LinearMap.fst F _ _)) := by
  have h := LinearMap.finrank_le_finrank_of_injective (blockMap_injective ht lab D hD)
  rw [Module.finrank_pi,Module.finrank_pi_fintype,Finset.sum_const,
    Finset.card_univ,smul_eq_mul] at h
  simpa only [Blocks,Fintype.card_finset_len,Fintype.card_fin] using h

private theorem no_vertical (lab : Labels r t)
    (D : Submodule F (Domain r t × Vec r)) (hD : (D : Set _) ⊆ doubleGraph lab)
    {w : Vec r} (hw : ((0:Domain r t),w) ∈ D) : w = 0 := by
  obtain ⟨x,y,he⟩ := hD hw
  have hv : x+y=0 := (congrArg Prod.fst he).symm
  have hh : x = y := by
    have heq : y + y = 0 := by
      funext J i
      exact twice _
    exact add_right_cancel (hv.trans heq.symm)
  subst y
  have h' : w = Q lab x + Q lab x := congrArg Prod.snd he
  rw [h']
  funext j
  exact twice _

theorem codim_eq (lab : Labels r t)
    (D : Submodule F (Domain r t × Vec r)) (hD : (D : Set _) ⊆ doubleGraph lab) :
    finrank F ((Domain r t × Vec r) ⧸ D) =
      r + finrank F (Domain r t ⧸ D.map (LinearMap.fst F _ _)) := by
  let p := (LinearMap.fst F (Domain r t) (Vec r)).comp D.subtype
  have hi : Function.Injective p := by
    rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    rintro ⟨⟨v,w⟩,hd⟩ he
    change v = 0 at he
    subst v
    have hw := no_vertical lab D hD hd
    subst w
    rfl
  have he : finrank F ↥(D.map (LinearMap.fst F _ _)) = finrank F ↥D := by
    have h := LinearMap.finrank_range_of_inj hi
    have hr : LinearMap.range p = D.map (LinearMap.fst F _ _) := by
      unfold p
      rw [LinearMap.range_comp,Submodule.range_subtype]
    rwa [hr] at h
  have hd := D.finrank_quotient_add_finrank
  have hc : finrank F (Vec r) = r := by unfold Vec; rw [Module.finrank_pi,Fintype.card_fin]
  rw [Module.finrank_prod,hc] at hd
  have hp := (D.map (LinearMap.fst F _ _)).finrank_quotient_add_finrank
  rw [he] at hp
  omega

/-- The exact binomial lower bound, with denominators cleared. -/
theorem graph_codim (ht : 1 ≤ t) (lab : Labels r t)
    (D : Submodule F (Domain r t × Vec r)) (hD : (D : Set _) ⊆ doubleGraph lab) :
    r * r.choose t + r.choose (2*t+1) ≤
      finrank F ((Domain r t × Vec r) ⧸ D) * r.choose t := by
  rw [codim_eq lab D hD,add_mul]
  exact Nat.add_le_add_left ((block_bound ht lab D hD).trans_eq (mul_comm _ _)) _

def defaultLabels (r t : ℕ) : Labels r t :=
  fun J => Fintype.equivOfCardEq (by unfold Pos; rw [ZMod.card,Fintype.card_coe,J.property])

end Quad.Cycle

#print axioms Quad.Cycle.graph_codim
#print axioms Quad.Cycle.blockMap_injective
