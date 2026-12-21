import GraphTerms.Groups
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

noncomputable section
open Finset
open scoped Classical
namespace GraphTerms

variable {G : Graph} {C I A J : VSet} {p : ℕ → ℕ}

def mult (G : Graph) (C D : VSet) : ℕ :=
  if Ind G D then 2^(C.card-extSize G C D) else 0

def q (l : ℕ → ℕ) (i : ℕ) := 2^(l i - 1) - 1

lemma q_formula {l : ℕ → ℕ} {i : ℕ} (h : 1 ≤ l i) :
    2^(l i) - 1 = 1 + 2*q l i := by
  unfold q
  have hp : 0 < 2^(l i - 1) := Nat.pow_pos (by decide)
  have eq : 2^(l i) = 2^(l i-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel h]
  omega

def hits (C A : VSet) := C.powerset.filter (fun D => A ⊆ D)

def mass (G : Graph) (C A : VSet) : ℕ :=
  (∑ D ∈ hits C A, mult G C D) * 2^A.card

def weight (G : Graph) (C : VSet) (l : ℕ → ℕ) (A : VSet) : ℕ :=
  mass G C A * ∏ i ∈ A, q l i

lemma Groups.pack (g : Groups G C I p) :
    ∑ A ∈ C.powerset, weight G C (sizes I p) A ≤ F G (C ∪ I) := by
  rw [union_comm,split_F G g.dis.symm]
  have small : ∀ R ∈ I.powerset, mult G C (R.image p) ≤ fiber G C R := by
    intro R hr
    unfold mult
    split
    · exact g.fiber_ind (mem_powerset.mp hr) ‹_›
    · exact Nat.zero_le _
  refine le_trans ?_ (sum_le_sum small)
  rw [sum_images C I p g.into (mult G C)]
  have expand (D : VSet) (hd : D ∈ C.powerset) :
      (∏ v ∈ D, (2^sizes I p v-1)) * mult G C D =
      ∑ A ∈ C.powerset, if A ⊆ D then mult G C D * 2^A.card * ∏ i ∈ A, q (sizes I p) i else 0 := by
    have pd : C.powerset.filter (fun A => A ⊆ D) = D.powerset := by
      ext A
      simp only [mem_filter,mem_powerset]
      exact ⟨And.right,fun h => ⟨h.trans (mem_powerset.mp hd),h⟩⟩
    have e : (∏ v ∈ D, (2^sizes I p v-1)) = ∏ v ∈ D, (1+2*q (sizes I p) v) :=
      prod_congr rfl fun v hv => q_formula (g.pos (mem_powerset.mp hd hv))
    rw [← sum_filter,pd,e,prod_one_add,sum_mul]
    refine sum_congr rfl fun A _ => ?_
    rw [prod_mul_distrib,prod_const]
    ring
  rw [sum_congr rfl expand,sum_comm]
  apply le_of_eq
  refine sum_congr rfl fun A _ => ?_
  unfold weight mass hits
  rw [sum_mul,sum_mul,sum_filter]

def interval (A J : VSet) := (J \ A).powerset.image (fun E => A ∪ E)

lemma interval_mem {D : VSet} (aj : A ⊆ J) : D ∈ interval A J ↔ A ⊆ D ∧ D ⊆ J := by
  constructor
  · intro h
    obtain ⟨E,hE,rfl⟩ := mem_image.mp h
    exact ⟨subset_union_left,union_subset aj ((mem_powerset.mp hE).trans sdiff_subset)⟩
  · rintro ⟨ad,dj⟩
    exact mem_image.mpr ⟨D \ A,mem_powerset.mpr (sdiff_subset_sdiff dj Subset.rfl),
      union_sdiff_of_subset ad⟩

lemma interval_card (aj : A ⊆ J) :
    (interval A J).card = 2^(J.card-A.card) := by
  unfold interval
  rw [card_image_of_injOn,card_powerset,card_sdiff_of_subset aj]
  intro X hx Y hy e
  have dx : Disjoint A X := disjoint_sdiff.mono_right (mem_powerset.mp hx)
  have dy : Disjoint A Y := disjoint_sdiff.mono_right (mem_powerset.mp hy)
  change A ∪ X = A ∪ Y at e
  ext v
  by_cases h : v ∈ A
  · simp [disjoint_left.mp dx h,disjoint_left.mp dy h]
  · simpa only [mem_union, h, false_or] using
      (show v ∈ A ∪ X ↔ v ∈ A ∪ Y by rw [e])

lemma interval_sum (aj : A ⊆ J) (jc : J ⊆ C) (ind : Ind G J)
    (e : J.card = extSize G C A) :
    (∑ D ∈ interval A J, mult G C D) * 2^A.card = 2^C.card := by
  have eq : ∀ D ∈ interval A J, mult G C D = 2^(C.card-J.card) := by
    intro D hd
    obtain ⟨ad,dj⟩ := (interval_mem aj).mp hd
    have maxe : extSize G C D = J.card :=
      le_antisymm ((ext_antitone ad).trans_eq e.symm) (ext_ge dj jc ind)
    simp [mult,ind.sub dj,maxe]
  rw [sum_congr rfl eq,sum_const,smul_eq_mul,interval_card aj,←pow_add,←pow_add]
  congr 1
  have := card_le_card aj
  have := card_le_card jc
  omega

lemma mass_lower (ac : A ⊆ C) (ind : Ind G A) : 2^C.card ≤ mass G C A := by
  obtain ⟨J,jc,aj,ij,eq⟩ := get_extension ac ind
  have sub : interval A J ⊆ hits C A := by
    intro D hd
    obtain ⟨ad,dj⟩ := (interval_mem aj).mp hd
    exact mem_filter.mpr ⟨mem_powerset.mpr (dj.trans jc),ad⟩
  unfold mass
  rw [← interval_sum aj jc ij eq]
  exact Nat.mul_le_mul_right _ (sum_le_sum_of_subset sub)

def Singles (B : VSet) := B.image (fun i => ({i}:VSet))

lemma sum_singles {M : Type} [AddCommMonoid M] (f : VSet → M) (B : VSet) :
    ∑ T ∈ Singles B, f T = ∑ i ∈ B, f {i} :=
  sum_image (by intro i _ j _ h; simpa using h)

lemma singles_mem {T B : VSet} : T ∈ Singles B ↔ ∃ i ∈ B, T = {i} := by
  simp only [Singles,mem_image,eq_comm]

/-- Independent pairs among the designated vertices L. -/
def pairs (G : Graph) (L : VSet) := L.powerset.filter (fun A => A.card = 2 ∧ Ind G A)

def bonus (G : Graph) (C : VSet) := mass G C ∅

lemma basic_bonus (G : Graph) (C : VSet) : 2^C.card ≤ bonus G C :=
  mass_lower (empty_subset C) (ind_empty G)

lemma Groups.score (g : Groups G C I p) {L : VSet} (lc : L ⊆ C)
    (large : ∀ v ∈ L, 2 ≤ sizes I p v) :
    bonus G C + 2^C.card * ((∑ i ∈ C, q (sizes I p) i) + (pairs G L).card)
    ≤ F G (C ∪ I) := by
  let w := weight G C (sizes I p)
  have d : Disjoint (Singles C) (pairs G L) := by
    rw [disjoint_left]
    intro A hA hB
    obtain ⟨i,_,rfl⟩ := singles_mem.mp hA
    simpa using (mem_filter.mp hB).2.1
  have skip : ∅ ∉ Singles C ∪ pairs G L := by
    simp [Singles,pairs]
  have sub : insert ∅ (Singles C ∪ pairs G L) ⊆ C.powerset := by
    refine insert_subset (mem_powerset.mpr (empty_subset C)) ?_
    apply union_subset
    · intro A hA
      obtain ⟨i,hi,rfl⟩ := singles_mem.mp hA
      exact mem_powerset.mpr (singleton_subset_iff.mpr hi)
    · exact fun _ h => mem_powerset.mpr ((mem_powerset.mp (mem_filter.mp h).1).trans lc)
  refine le_trans ?_ ((sum_le_sum_of_subset (f := w) sub).trans g.pack)
  rw [sum_insert skip,sum_union d,sum_singles,Nat.mul_add]
  have w0 : w ∅ = bonus G C := by simp [w,weight,bonus]
  rw [w0]
  apply Nat.add_le_add_left
  apply Nat.add_le_add
  · rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    simp only [w,weight,prod_singleton]
    exact Nat.mul_le_mul_right _ (mass_lower (singleton_subset_iff.mpr hi) (ind_one G i))
  · rw [Nat.mul_comm,← Nat.nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun A hA => ?_
    obtain ⟨sub,_,ind⟩ := mem_filter.mp hA
    have al := mem_powerset.mp sub
    have b : 1 ≤ ∏ v ∈ A, q (sizes I p) v := by
      apply Nat.succ_le_of_lt
      apply Finset.prod_pos
      intro v hv
      have hv' := large v (al hv)
      have e : 2^1 ≤ 2^(sizes I p v-1) := Nat.pow_le_pow_right (by decide) (by omega)
      unfold q
      omega
    exact le_trans (mass_lower (al.trans lc) ind) (Nat.le_mul_of_pos_right _ b)

end GraphTerms
