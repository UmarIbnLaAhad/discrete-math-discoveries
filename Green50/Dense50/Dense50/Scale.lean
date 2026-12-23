module
public import Dense50.BasicH
public import Dense50.Batch
public import Dense50.ProfileChain
import Mathlib.Data.Fintype.Sets
/-! One regularizing restriction or a common restriction controlling
the input and a posterior with m independent observations. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family
variable {S U T : Flat G} {P : LawFam G} {l : ℝ}

omit [DecidableEq G] in
lemma peak (S : Flat G) (f : Flat G → ℝ) :
    ∃ U : Flat G, U ≤ S ∧ ∀ T : Flat G, T ≤ S → f T ≤ f U := by
  classical
  let _ : Fintype (Flat G) := Fintype.ofInjective (fun T : Flat G => (T : Set G))
    (fun _ _ e => SetLike.coe_injective e)
  let E := univ.filter fun T : Flat G => T ≤ S
  obtain ⟨U,hu,hm⟩ := E.exists_max_image f ⟨S,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  exact ⟨U,(mem_filter.mp hu).2,fun T ht => hm T (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

omit [DecidableEq G] in
lemma regular (hp : Fits P S) (l : ℝ) :
    ∃ U, U ≤ S ∧ l * tax S U ≤ h S P ∧ Spread U (cut P U) l := by
  obtain ⟨U,hu,e⟩ := peak S fun T => profile S P T - l * tax S T
  have k := e S le_rfl
  change profile S P S - l * tax S S ≤ profile S P U - l * tax S U at k
  rw [profile_top hp, show tax S S = 0 from sub_self _] at k
  refine ⟨U,hu, by linarith only [k,prof_le S U P],?_⟩
  intro T ht
  have f := e T (ht.trans hu)
  rw [profile_cut P S ht]
  change profile S P T - l * tax S T ≤ profile S P U - l * tax S U at f
  rw [tax_add S U T] at f
  linarith only [f]

lemma batch_profile (S U T : Flat G) (P : LawFam G) (m : ℕ) (htu : T ≤ U) :
    profile U (batch (cut P U) m) T =
    profile S (batch P m) T - profile S (batch P m) U := by
  rw [← profile_cut (batch P m) S htu]
  exact congrArg (fun x : ℝ => tax U T - x) (batch_cut P U m _)

lemma batch_obs_cut (S U : Flat G) (P : LawFam G) (m : ℕ) :
    obs U (cut P U) m =
    obs S P m - (m:ℝ)*profile S P U + profile S (batch P m) U := by
  have e : h U (batch (cut P U) m) = h U (cut (batch P m) U) := batch_cut P U m _
  rw [obs,obs,e,h_cut P S U,h_cut (batch P m) S U]
  ring

theorem common (hp : Fits P S) (sp : Spread S P l) (m : ℕ) (hm : 0<m) :
    ∃ U, U ≤ S ∧ h U (cut P U) ≤ h S P ∧ obs S P m ≤ obs U (cut P U) m ∧
      Spread U (cut P U) (3/2*l) ∧ Spread U (batch (cut P U) m) (3*m*l) := by
  let Q := batch P m
  have hq : Fits Q S := batch_fits hp _
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  let w (T : Flat G) := profile S Q T + 2*m*profile S P T - 3*m*l*tax S T
  obtain ⟨U,hu,e⟩ := peak S w
  have k := e S le_rfl
  unfold w at k
  rw [profile_top hp, profile_top hq,show tax S S = 0 by exact sub_self _] at k
  have a := mul_le_mul_of_nonneg_left (sp U hu) mp.le
  refine ⟨U,hu,?_,?_,?_,?_⟩
  · rw [h_cut P S]
    exact sub_le_self _ (profile_nonneg hp hu)
  · rw [batch_obs_cut]
    unfold Q at k
    linarith only [a,k]
  · intro T ht
    have b := e T (ht.trans hu)
    unfold w at b
    rw [tax_add S U T] at b
    rw [profile_cut P S ht]
    apply le_of_mul_le_mul_left _ mp
    linarith only [b,profile_mono Q S ht]
  · intro T ht
    have b := e T (ht.trans hu)
    unfold w at b
    rw [tax_add S U T] at b
    rw [batch_profile S U T P m ht]
    change profile S Q T - profile S Q U ≤ _
    linarith only [b,mul_le_mul_of_nonneg_left (profile_mono P S ht) mp.le]
