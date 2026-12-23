module
public import Dense50.Witnesses
public import Dense50.SharpChannel
public import Mathlib.Data.Fintype.Powerset
/-! Matching minimax estimates for binary total variation almost periods.
The lower result constructs finite sets with exact prescribed cardinalities
and a single test working for all affine translates of all eligible flats. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50.Lower
variable {I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] [DecidableEq D]

def scale (r : I → ℝ) (η : ℝ) (S : Finset I) :=
  ((∏ i ∈ S, r i)/η^2)^(1/((S.card:ℝ)-1))

def minimumScale (r : I → ℝ) (η R : ℝ) :=
  (∃ S : Finset I, 2 ≤ S.card ∧ R = scale r η S) ∧
  ∀ S : Finset I, 2 ≤ S.card → R ≤ scale r η S

omit [DecidableEq I] in
theorem exists_scale (r : I → ℝ) (η : ℝ) (k : 2 ≤ Fintype.card I) :
    ∃ R : ℝ, minimumScale r η R := by
  let A := univ.filter (fun s : Finset I => 2 ≤ s.card)
  have h : A.Nonempty :=
    ⟨univ,mem_filter.mpr ⟨mem_univ _,by simpa using k⟩⟩
  obtain ⟨S,hs,a⟩ := A.exists_min_image (scale r η) h
  exact ⟨_,⟨S,(mem_filter.mp hs).2,rfl⟩,fun s ht => a s (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

theorem common_test (d : I → ℕ) (hd : ∀ i, 1 ≤ d i)
    {η R : ℝ} (pe : 0 < η) (he : η ≤ 1/4)
    (m : minimumScale (fun i => d i) η R) :
    witnessSet d η (c₀*R) := by
  obtain ⟨⟨S,hS,eq⟩,minim⟩ := m
  have prodP (s : Finset I) : 0 < ∏ i ∈ s,(d i:ℝ) :=
    prod_pos fun i _ => Nat.cast_pos.mpr (hd i)
  have pr : 0 < R := by rw [eq,scale]; exact rpow_pos_of_pos (div_pos (prodP _) (by positivity)) _
  obtain ⟨i₀,_,hmin⟩ := univ.exists_min_image d
    (show (univ : Finset I).Nonempty from (card_pos.mp (show 0 < S.card by omega)).mono (subset_univ _))
  refine from_scale d i₀ hd (fun i => hmin i (mem_univ _)) pr pe he ?_
  intro T ht
  have b := minim T ht
  unfold scale at b
  rw [show 1/((T.card:ℝ)-1)=((↑(T.card-1):ℝ))⁻¹ by
    rw [Nat.cast_sub (by omega),Nat.cast_one,one_div]] at b
  have z := pow_le_pow_left₀ pr.le b (T.card-1)
  rw [rpow_inv_natCast_pow (div_pos (prodP _) (by positivity)).le (by omega)] at z
  exact (mul_comm _ _).le.trans ((le_div_iff₀ (sq_pos_of_pos pe)).mp z)

/-- One constant, one bounded test, arbitrary positive integer deficiencies.
The witnesses use a product of binary coordinate cubes as ambient space.
No special assumptions on equality, parity or relative size of the inputs. -/
theorem sharp_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : Type) [Fintype A] [DecidableEq A],
      2 ≤ Fintype.card A → ∀ d : A → ℕ, (∀ i, 1 ≤ d i) →
        ∀ η : ℝ, 0 < η → η ≤ 1/4 →
        ∃ R : ℝ, minimumScale (fun i => d i) η R ∧
          ∃ d₀ b n : ℕ, ∃ X : A → Finset (Ambient d₀ b n), ∃ hx : ∀ i, (X i).Nonempty,
            (∀ i, (X i).card * 2^(d i) = Fintype.card (Ambient d₀ b n)) ∧
            (∀ i j, d i = d j → X i = X j) ∧
            ∃ f : Ambient d₀ b n → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
              ∀ T : Flat (Ambient d₀ b n), (codim T:ℝ) ≤ c*R →
              ∀ v : Ambient d₀ b n,
                η < expect (∑ i, unifOn (hx i)) f -
                  expect (uni T) (fun t =>
                    expect (∑ i, unifOn (hx i)) (fun x => f (v+t.val+x))) := by
  refine ⟨c₀,by unfold c₀; positivity,?_⟩
  intro A _ _ k d hd η pe he
  obtain ⟨R,m⟩ := exists_scale (fun i => d i) η k
  exact ⟨R,m,common_test d hd pe he m⟩

theorem sharp_upper :
    ∃ C : ℝ, 0 < C ∧
    ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module F E],
    ∀ (A : Type) [Fintype A] [DecidableEq A], 2 ≤ Fintype.card A →
    ∀ p : A → Point E, ∀ η : ℝ, 0 < η →
      ∃ R : ℝ, minimumScale (fun i => bits (p i)) η R ∧
      ∃ T : Flat E, (codim T:ℝ) ≤ C*R ∧
        ∀ v ∈ T, ∀ D : E → Bool, |swing (∑ i,p i) v D| < η := by
  obtain ⟨C,hC,g⟩ := mixed_periods
  refine ⟨C,hC,?_⟩
  intro E _ _ _ _ A _ _ k p η pe
  obtain ⟨R,m⟩ := exists_scale (fun i => bits (p i)) η k
  obtain ⟨S,u,e⟩ := m.1
  refine ⟨R,m,?_⟩
  rw [e]
  exact g E A p S u η pe

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Module F G]

omit [DecidableEq G] in
lemma gap_event (p : Point G) (f : G → ℝ) (b : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (v : G) :
    ∃ A : G → Bool, gap p f v ≤ |swing p v A| := by
  let a (x : G) := decide (p.p (v+x) ≤ p.p x)
  refine ⟨a, le_trans ?_ (neg_le_abs _)⟩
  rw [gap,swing,event_eq,event_eq,neg_sub,expect,expect]
  rw [←Point.sum_flip (fun x => p.p x * f (v+x)) v,
      ←Point.sum_flip (fun x => p.p x * (if a (v+x) then (1:ℝ) else 0)) v]
  simp only [flip_twice,←sum_sub_distrib,←sub_mul]
  apply sum_le_sum
  intro x _
  by_cases h : p.p (v+x) ≤ p.p x
  · simp only [a,decide_eq_true h,ite_true]
    exact mul_le_mul_of_nonneg_left (b x).2 (sub_nonneg.mpr h)
  · simp only [a,decide_eq_false h,Bool.false_eq_true,ite_false,mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge h)) (b x).1

theorem tv_excluded {p : Point G} {f : G → ℝ} (b : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {η : ℝ} {T : Flat G} (g : distinguishes p f η T 0) :
    ∃ v ∈ T, ∃ A : G → Bool, η < |swing p v A| := by
  by_contra! bad
  rw [distinguishes,average_gap] at g
  apply g.not_ge
  refine le_trans ?_ (expect_flat (uni T) η).le
  apply sum_le_sum
  intro i _
  simp only [zero_add]
  obtain ⟨A,h⟩ := gap_event p f b i.val
  exact mul_le_mul_of_nonneg_left (h.trans (bad _ i.property A)) ((uni T).law.1 _)

#print axioms tv_excluded

#print axioms sharp_lower
#print axioms sharp_upper
#print axioms Dense50.ten_endpoint
#print axioms Dense50.relative_channel
end Dense50.Lower
