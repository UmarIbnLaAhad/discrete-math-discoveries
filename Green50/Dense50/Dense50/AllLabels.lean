module
public import Dense50.Branch
import Mathlib.Tactic.FieldSimp
/-! Simultaneous regularization of arbitrarily many labelled inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family
variable {I : Type} [Fintype I] [DecidableEq I] {S : Finset I} {j : ℕ}

theorem chosen_family (A : ℝ) (pa : 0 < A)
    (k : ∀ l : ℝ, 0 < l → ∀ t : ℕ, UniformSteps l (A*l) t)
    (a : I → LawFam G) (hz : ∀ i ∈ S, 0 < h ⊤ (a i))
    (hj : 1 ≤ j) (hs : S.card = j+1) {η : ℝ} (he : 0 < η) :
    ∃ T : Flat G,
      tax ⊤ T ≤ (8*exp 2*A)*((∏ i ∈ S,h ⊤ (a i))/η^2)^((j:ℝ)⁻¹) ∧
      eachOnce a (residual T) 0 S ≤ η^2/8 := by
  obtain ⟨p,hp,ph,pb,b⟩ := select_family a hz hj hs
  let P := combine a hp
  let L := ∏ i ∈ S,h ⊤ (a i)
  have pl : 0 < L := prod_pos hz
  let Q := (L/η^2)^((j:ℝ)⁻¹)
  have pq : 0 < Q := by unfold Q; positivity
  have qj : Q^j = L/η^2 := by
    rw [←rpow_natCast]
    exact Real.rpow_inv_rpow (by positivity) (Nat.cast_pos.mpr hj : 0 < (j:ℝ)).ne'
  let l := h ⊤ P/(8*exp 2*Q*A)
  change 0 < h ⊤ P at ph
  have cl : 0 < l := by unfold l; positivity
  have fit : Fits P ⊤ := fun _ _ _ _ _ _ => Submodule.mem_top
  obtain ⟨T,ht,c,sp⟩ := regular fit l
  have t := k l cl j G T _ (fits_cut _ _) sp
  have n : h T (cut P T) ≤ h ⊤ P := by
    rw [h_cut _ ⊤]
    exact sub_le_self _ (profile_nonneg fit ht)
  have r := t.trans (mul_le_mul_of_nonneg_left n (by positivity))
  have est := scale_product pa ph pb pq pl b he qj
  change 8*(A*l)^j*h ⊤ P ≤ _ at est
  refine ⟨T,?_,?_⟩
  · apply le_of_mul_le_mul_left _ cl
    refine c.trans_eq ?_
    change h ⊤ P = l * (8*exp 2*A*Q)
    unfold l
    field_simp
  · have g := branch_bound a hp T hs
    change _ ≤ h T (foldLaw (cut P T) j) at g
    apply le_of_mul_le_mul_left _ pb
    linarith only [g,r,est]

def lastFamily (a : I → Point G) (Y : LawFam G) : Option I → LawFam G
  | none => Y
  | some i => Family.pure (a i)

def plusIndex (I : Type) [Fintype I] [DecidableEq I] : Finset (Option I) :=
  insert none (univ.map (Function.Embedding.some (α:=I)))

lemma before_last (a : I → Point G) (Y : LawFam G) (f : Point G → ℝ) :
    eachOnce (lastFamily a Y) f 0 (plusIndex I) =
      Y.avg (fun y => f ((∑ i, a i)+y)) := by
  let A : Finset (Option I) := univ.map Function.Embedding.some
  have n : (none : Option I) ∉ A := by simp [A]
  have l : plusIndex I = insert none A := rfl
  rw [l,once_cons _ _ _ (mem_insert_self none A),erase_insert n]
  let v : Option I → Point G := fun i => i.elim 0 a
  have p : ∀ i ∈ A, lastFamily a Y i = Family.pure (v i) := by
    intro i hi
    obtain ⟨b,_,rfl⟩ := mem_map.mp hi
    rfl
  apply Y.avg_congr
  intro i _
  rw [once_pure v p,zero_add]
  have e : (∑ j ∈ A, v j) = ∑ j, a j := by unfold A; rw [sum_map]; rfl
  rw [e,add_comm]

lemma family_bound (A : ℝ) (pa : 0 < A)
    (k : ∀ l : ℝ, 0 < l → ∀ t : ℕ, UniformSteps l (A*l) t)
    (a : I → Point G) (ha : ∀ i, 0 < loss ⊤ (a i)) (n : 1 ≤ Fintype.card I)
    (Y : LawFam G) (py : 0 < h ⊤ Y) {δ : ℝ} (pδ : 0 < δ) :
    ∃ T : Flat G,
      tax ⊤ T ≤ (8*exp 2*A)*((∏ i,loss ⊤ (a i))/δ)^((Fintype.card I:ℝ)⁻¹) ∧
      (Y.avg fun y => residual T ((∑ i,a i)+y)) ≤ δ/2*h ⊤ Y := by
  have p : ∀ i ∈ plusIndex I, 0 < h ⊤ (lastFamily a Y i) := by
    rintro (_|i) _
    · exact py
    simpa only [lastFamily,h,avg_pure] using ha i
  have hI : (plusIndex I).card = Fintype.card I + 1 := by simp [plusIndex]
  obtain ⟨T,co,e⟩ := chosen_family A pa k _ p n hI
    (show 0 < √(δ*h ⊤ Y) by positivity)
  rw [before_last,Real.sq_sqrt (by positivity)] at e
  have m : (∏ i ∈ plusIndex I, h ⊤ (lastFamily a Y i)) =
      h ⊤ Y * ∏ i, loss ⊤ (a i) := by
    rw [plusIndex,prod_insert (by simp),prod_map]
    simp only [Function.Embedding.some_apply,lastFamily,h,avg_pure]
  rw [Real.sq_sqrt (by positivity),m,mul_comm δ,mul_div_mul_left _ _ py.ne'] at co
  exact ⟨T,co,by linarith only [e,mul_pos pδ py]⟩

#print axioms family_bound
end Dense50
