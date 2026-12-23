module
public import Dense50.Weights
import Mathlib.Tactic.FieldSimp
/-! Translation of a convolution and the mixed entropy-to-TV bound. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family

omit [Module (ZMod 2) G] in
lemma event_translate (p q : Point G) (A : G → Bool) :
    event (p.plus q).p A =
      ∑ x, p.p x * event q.p (fun y => A (x+y)) := by
  change event (push (fun z : G × G => z.1+z.2) (independent p.p q.p)) A = _
  rw [event_push]
  simp only [Fintype.sum_prod_type,event_eq,mul_sum,independent,mul_assoc]

omit [Module (ZMod 2) G] in
theorem shift_control (p q : Point G) (v : G) (D : G → Bool) :
    ∃ A : G → Bool, |swing (p+q) v D| ≤ |swing q v A| := by
  let F (x : G) (t : G) := D (x+t)
  obtain ⟨x,_,m⟩ := univ.exists_max_image (fun y => |swing q v (F y)|) univ_nonempty
  refine ⟨F x,?_⟩
  have e : swing (p+q) v D = ∑ y, p.p y*swing q v (F y) := by
    rw [swing,add_eq_plus,event_translate,event_translate]
    simp only [swing,F,mul_sub,sum_sub_distrib,add_left_comm v]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y, p.p y * |swing q v (F x)| := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (p.law.1 i)]
      exact mul_le_mul_of_nonneg_left (m i hi) (p.law.1 _)
    _ = _ := by rw [←sum_mul,p.law.2,one_mul]

theorem event_extra (p : Point G) {q : Point G} {T : Flat G} (hq : q.within T)
    {v : G} (hv : v ∈ T) (D : G → Bool) :
    swing (p+q) v D ^ 2 ≤ 4*loss T q := by
  obtain ⟨A,ha⟩ := shift_control p q v D
  exact (sq_le_sq.mpr ha).trans (event_coset hq hv A)

variable {I : Type} [Fintype I] [DecidableEq I] {S : Finset I} {j : ℕ}

lemma combined_test (a : I → Point G) {p : I → ℝ} (hp : Law p)
    (hs : S.card = j+1) (T : Flat G) {v : G} (hv : v ∈ T)
    (D : G → Bool) (x : Point G) :
    (S.card.factorial:ℝ) * (∏ i ∈ S,p i) * swing (x+∑ i ∈ S,a i) v D ^ 2 ≤
       4*h T (foldLaw (cut (familyOn a hp) T) j) := by
  refine (mixed_factor a hp T v D S x).trans ?_
  rw [hs,iterate_fold,h,←avg_mul]
  exact Family.avg_le _ fun i hi => event_extra x (fits_fold (fits_cut _ T) j i hi) hv D

theorem scale_product {A H b L Q : ℝ} (pa : 0 < A) (ph : 0 < H)
    (_pb : 0 < b) (pq : 0 < Q) (pl : 0 < L)
    (p : 8*H^(j+1) ≤ (8*exp 2)^j*b*L) {η : ℝ} (he : 0 < η)
    (t : Q^j = L/η^2) :
    8*(A * (H / (8 * exp 2 * Q * A)))^j*H ≤ b*η^2 := by
  rw [show A*(H/(8*exp 2*Q*A))=H/((8*exp 2)*Q) by field_simp]
  rw [div_pow,mul_pow,t]
  rw [pow_succ] at p
  field_simp
  linarith only [p]

theorem chosen_law (A : ℝ) (pa : 0 < A)
    (k : ∀ l : ℝ, 0 < l → ∀ t : ℕ, UniformSteps l (A*l) t)
    (a : I → Point G) (hz : ∀ i ∈ S, 0 < bits (a i))
    (hj : 1 ≤ j) (hs : S.card = j+1) {η : ℝ} (he : 0 < η) :
    ∃ T : Flat G,
      (codim T : ℝ) ≤ (8*exp 2*A/log 2)*((∏ i ∈ S,bits (a i))/η^2)^((j:ℝ)⁻¹) ∧
      ∀ v ∈ T, ∀ D : G → Bool, |swing (∑ i, a i) v D| < η := by
  obtain ⟨p,hp,ph,pb,b⟩ := select_weights a hz hj hs
  let P := familyOn a hp
  let L := ∏ i ∈ S,bits (a i)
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
  · rw [tax_top] at c
    apply le_of_mul_le_mul_left _ cl
    apply le_of_mul_le_mul_right _ pos_two
    rw [mul_assoc]
    refine c.trans_eq ?_
    change h ⊤ P = l * (8*exp 2*A/log 2*Q)*log 2
    unfold l
    have t := pos_two
    field_simp
  intro v hv D
  have g := combined_test a hp hs T hv D (∑ i ∈ univ \ S, a i)
  rw [sum_sdiff (subset_univ S)] at g
  change (S.card.factorial:ℝ)*(∏ i ∈ S,p i)*swing (∑ i, a i) v D^2 ≤
     4*h T (foldLaw (cut P T) j) at g
  apply lt_of_not_ge
  intro ge
  have eq := sq_le_sq.mpr (by rwa [abs_of_pos he] : |η| ≤ |swing (∑ i, a i) v D|)
  linarith only [est,g,r,mul_le_mul_of_nonneg_left eq pb.le,mul_pos pb (sq_pos_of_pos he)]

#print axioms chosen_law
end Dense50
