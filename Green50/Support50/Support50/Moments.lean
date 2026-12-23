module
public import Support50.Index
/-! The square-free moment map and triangular elimination, over the two-element field. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section

open Finset
namespace Support50


variable {n : ℕ}

def mon (x : V n) (S : J n) := ∏ i ∈ S, x i
def moment (f : Cube n) (S : J n) : F := ∑ x, f x * mon x S
def Supported (A : Finset (V n)) (f : Cube n) : Prop := ∀ x, f x ≠ 0 → x ∈ A
def Lead (f : Cube n) (S : J n) : Prop :=
  moment f S ≠ 0 ∧ ∀ T, moment f T ≠ 0 → wt S ≤ wt T

def pivots (A : Finset (V n)) : Family n := by
  classical
  exact univ.filter fun S => ∃ f, Supported A f ∧ Lead f S

lemma mem_pivots {A : Finset (V n)} {S : J n} :
    S ∈ pivots A ↔ ∃ f, Supported A f ∧ Lead f S := by
  classical
  simp [pivots]

lemma delta (x z : V n) :
    (∏ i, (z i + (1 + x i))) = if z = x then 1 else 0 := by
  by_cases h : z=x
  · subst z
    rw [ite_eq_left rfl]
    exact prod_eq_one fun i _ => (show ∀ a : F, a+(1+a)=1 by decide) _
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ i) ((show ∀ a b : F, a≠b → a+(1+b)=0 by decide) _ _ hi)

theorem invert (f : Cube n) (x : V n) :
    f x = ∑ S : J n, moment f S * (∏ i ∈ Sᶜ, (1 + x i)) := by
  unfold moment mon
  simp_rw [sum_mul]
  rw [sum_comm]
  have h (z : V n) :
      (∑ S : J n, f z * (∏ i ∈ S, z i) * ∏ i ∈ Sᶜ, (1+x i))
        = if z=x then f z else 0 := by
    have e : (if z=x then f z else 0) = f z * (if z=x then 1 else 0) := by split <;> simp
    rw [e,← delta]
    simp only [Fintype.prod_add z (fun i => 1+x i),mul_sum,mul_assoc]
  simp_rw [h]
  simp

theorem has_lead {f : Cube n} (h : f ≠ 0) : ∃ S, Lead f S := by
  let W := univ.filter fun S : J n => moment f S ≠ 0
  have hn : W.Nonempty := by
    by_contra hs
    apply h
    funext x
    rw [invert f x]
    apply sum_eq_zero
    intro s m
    have hz : moment f s = 0 := by
      by_contra k
      exact hs ⟨s,mem_filter.mpr ⟨m,k⟩⟩
    rw [hz,zero_mul]
  obtain ⟨s,hs,t⟩ := W.exists_min_image wt hn
  exact ⟨s,(mem_filter.mp hs).2,fun i hi => t _ (mem_filter.mpr ⟨mem_univ i,hi⟩)⟩

private lemma moment_sub (f g : Cube n) (S : J n) :
    moment (f-g) S = moment f S - moment g S := by
  simp [moment,sub_mul,sum_sub_distrib]

def prolong (A : Finset (V n)) (f : A → F) : Cube n :=
  fun x => if h : x ∈ A then f ⟨x,h⟩ else 0

theorem pivots_card (A : Finset (V n)) : A.card ≤ (pivots A).card := by
  classical
  let code : (A → F) → (pivots A → F) := fun f S => moment (prolong A f) S.val
  have inj : Function.Injective code := by
    intro f g h
    have hs : Supported A (prolong A f - prolong A g) := by
      intro x hx
      by_contra k
      exact hx (by simp [prolong,k])
    have he : prolong A f - prolong A g = 0 := by
      by_contra k
      obtain ⟨s,j⟩ := has_lead k
      have m : s ∈ pivots A := mem_pivots.mpr ⟨_,hs,j⟩
      exact j.1 (by rw [moment_sub]; exact sub_eq_zero.mpr (congrFun h ⟨s,m⟩))
    funext x
    have e := congrFun (sub_eq_zero.mp he) x.val
    simpa [prolong,x.property] using e
  have b := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fun,Fintype.card_coe,F,ZMod.card] at b
  exact (pow_right_strictMono₀ (show 1 < (2:ℕ) by decide)).le_iff_le.mp b
def Closed (D : Family n) : Prop :=
  ∀ (S : J n), S ∈ D → ∀ i, S.erase i ∈ D

lemma mono_insert (S : J n) (i : Fin n) (x : V n) :
    x i * mon x S = mon x (insert i S) := by
  unfold mon
  by_cases h : i ∈ S
  · rw [insert_eq_of_mem h,← mul_prod_erase _ _ h,← mul_assoc]
    rw [(show ∀ a : F, a*a=a by decide) (x i)]
  · rw [prod_insert h]

lemma moment_bit (f : Cube n) (i : Fin n) (T : J n) :
    moment (fun x => f x * x i) T = moment f (insert i T) := by
  simp only [moment,mul_assoc,mono_insert]

lemma pivots_closed (A : Finset (V n)) : Closed (pivots A) := by
  intro S h i
  by_cases k : i ∈ S
  · obtain ⟨f,hs,hn,hl⟩ := mem_pivots.mp h
    refine mem_pivots.mpr ⟨fun x => f x * x i,?_,?_,?_⟩
    · intro x hx
      apply hs x
      intro he
      exact hx (by simp [he])
    · rw [moment_bit,insert_erase k]
      exact hn
    · intro T ht
      rw [moment_bit] at ht
      have l := hl _ ht
      have e := wt_insert (notMem_erase i S)
      rw [insert_erase k] at e
      by_cases m : i ∈ T
      · rw [insert_eq_of_mem m] at l
        omega
      · rw [wt_insert m] at l
        omega
  · rwa [erase_eq_of_notMem k]
