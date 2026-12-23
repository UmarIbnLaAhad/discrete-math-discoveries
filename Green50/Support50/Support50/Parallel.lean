module
public import Support50.Triple
/-! In each parallel section of a set use its own pivot family, retaining
the common order on the linear space. Ten tuples need not be in the same
section for the support conclusion to recover the entire output section. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section
open Finset
open scoped Pointwise
namespace Support50

variable {n : ℕ} {G : Type} [DecidableEq G]

def slice (A : Finset (G × V n)) (z : G) : Finset (V n) :=
  univ.filter fun x => (z,x) ∈ A

lemma mem_slice {A : Finset (G × V n)} {z : G} {x : V n} :
    x ∈ slice A z ↔ (z,x) ∈ A := by simp [slice]

def sectionFamily (A : Finset (G × V n)) : Family n := by
  classical
  exact univ.filter fun S => ∃ z, S ∈ pivots (slice A z)

lemma section_iff {A : Finset (G × V n)} {S : J n} :
    S ∈ sectionFamily A ↔ ∃ z, S ∈ pivots (slice A z) := by
  classical
  simp [sectionFamily]

lemma section_good {A : Finset (G × V n)} (h : A.Nonempty) :
    Good univ (sectionFamily A) := by
  obtain ⟨⟨z,x⟩,hx⟩ := h
  constructor
  · have g := good_pivots (show (slice A z).Nonempty from ⟨x,mem_slice.mpr hx⟩)
    obtain ⟨s,hs⟩ := card_pos.mp g.positive
    exact card_pos.mpr ⟨s,section_iff.mpr ⟨z,hs⟩⟩
  · exact fun s _ => subset_univ s
  · intro s hs i
    obtain ⟨v,hv⟩ := section_iff.mp hs
    exact section_iff.mpr ⟨v,pivots_closed _ _ hv i⟩

lemma section_add [AddCommMonoid G] {A B : Finset (G × V n)} {S T : J n}
    (h : S ∈ sectionFamily A) (k : T ∈ sectionFamily B) (d : Disjoint S T) :
    S ∪ T ∈ sectionFamily (A+B) := by
  obtain ⟨x,hs⟩ := section_iff.mp h
  obtain ⟨y,ht⟩ := section_iff.mp k
  obtain ⟨f,hf,fp⟩ := mem_pivots.mp hs
  obtain ⟨g,hg,gp⟩ := mem_pivots.mp ht
  refine section_iff.mpr ⟨x+y,mem_pivots.mpr ⟨conv f g, ?_, fp.conv gp d⟩⟩
  intro z hz
  obtain ⟨a,b,ha,hb,rfl⟩ := conv_support hz
  exact mem_slice.mpr (Finset.mem_add.mpr ⟨(x,a),mem_slice.mp (hf a ha),
    (y,b),mem_slice.mp (hg b hb),rfl⟩)

lemma full_of_univ {A : Finset (G × V n)}
    (e : univ ∈ sectionFamily A) : ∃ z, ∀ x : V n, (z,x) ∈ A := by
  obtain ⟨z,hz⟩ := section_iff.mp e
  obtain ⟨f,s,a,b⟩ := mem_pivots.mp hz
  refine ⟨z,fun x => mem_slice.mp (s _ ?_)⟩
  rw [invert f x, sum_eq_single univ]
  · simpa using a
  · intro T _ ht
    have m : moment f T = 0 := by
      by_contra k
      exact (lt_of_lt_of_le (wt_card (card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ T,ht⟩))) (b T k)).false
    rw [m,zero_mul]
  · exact fun h => (h (mem_univ _)).elim

lemma use_more [AddCommMonoid G] {A : Finset (G × V n)} {t : ℕ}
    (high : ∀ T : J n, T.card ≤ t → T ∈ sectionFamily A)
    {S : J n} {j : ℕ} (start : S ∈ sectionFamily (j • A))
    (k : ℕ) : ∃ T ∈ sectionFamily ((j+k) • A), n-T.card ≤ n-S.card-k*t := by
  induction k with
  | zero => exact ⟨S,start,by simp⟩
  | succ k ih =>
    obtain ⟨T,hT,ht⟩ := ih
    obtain ⟨R,hr,he⟩ := exists_subset_card_eq (min_le_right t Tᶜ.card)
    have hd := Finset.disjoint_of_subset_right hr disjoint_compl_right
    have h := section_add hT (high R (he.le.trans (min_le_left _ _))) hd
    refine ⟨T∪R,?_,?_⟩
    · rw [← Nat.add_assoc,add_nsmul _ (j+k) 1,one_nsmul]
      exact h
    · rw [card_union_of_disjoint hd,he,card_compl,Fintype.card_fin,Nat.succ_mul]
      omega

theorem section_gain [AddCommMonoid G] {A : Finset (G × V n)} (h : A.Nonempty) :
    ∃ S ∈ sectionFamily ((3:ℕ) • A),
      H^(n-S.card) * ((sectionFamily A).card:ℝ)^3 ≤ 8^n := by
  have g := section_good h
  obtain ⟨s,hs,t,ht,u,hu,a,b,c,z⟩ := disjoint_cover univ _ _ _ g g g
  refine ⟨(s∪t)∪u,?_,?_⟩
  · rw [show (3:ℕ)=2+1 by rfl,add_nsmul,one_nsmul,two_nsmul]
    exact section_add (section_add hs ht a) hu (Finset.disjoint_union_left.mpr ⟨b,c⟩)
  · rw [card_univ,Fintype.card_fin,← card_union_of_disjoint a,
        ← card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨b,c⟩)] at z
    have h0 := weight_to_degree z (by simpa using card_le_univ ((s∪t)∪u)) le_rfl
    push_cast at h0
    simpa only [pow_succ,pow_zero,one_mul] using h0

theorem ten_section [AddCommMonoid G] {A : Finset (G × V n)} (h : A.Nonempty) {t : ℕ}
    (high : ∀ T : J n, T.card ≤ t → T ∈ sectionFamily A)
    (size : (8:ℝ)^n < H^(7*t+1) * ((sectionFamily A).card:ℝ)^3) :
    ∃ z, ∀ x : V n, (z,x) ∈ (10:ℕ) • A := by
  obtain ⟨S,hs,q⟩ := section_gain h
  have e : n-S.card ≤ 7*t := by
    by_contra! g
    exact (not_le.mpr size) ((mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ H_one (by omega : 7*t+1 ≤ n-S.card)) (by positivity)).trans q)
  obtain ⟨T,hT,ht⟩ := use_more high hs 7
  have hu := eq_univ_of_card T (by
    have c := card_le_univ T
    rw [Fintype.card_fin] at c ⊢
    omega)
  rw [hu] at hT
  exact full_of_univ hT

#print axioms ten_section
