import GraphTerms.Packing

noncomputable section
open Finset
open scoped Classical
namespace GraphTerms

variable {G : Graph} {C I T : VSet} {p : ℕ → ℕ}

def Complete (G : Graph) (C : VSet) : Prop :=
  ∀ ⦃u⦄, u ∈ C → ∀ ⦃v⦄, v ∈ C → u ≠ v → G.Adj u v

lemma Complete.sub (hc : Complete G C) (ts : T ⊆ C) : Complete G T :=
  fun _ hx _ hy => hc (ts hx) (ts hy)

lemma Complete.small (hc : Complete G C) (ts : T ⊆ C) (ind : Ind G T) :
    T.card ≤ 1 := by
  refine card_le_one.mpr fun i hi j hj => ?_
  by_contra ne
  exact ind hi hj (hc (ts hi) (ts hj) ne)

lemma Complete.alt_val (hc : Complete G C) : alt (val G) C = 1-C.card := by
  induction C using Finset.induction_on with
  | empty => simp [val]
  | @insert v C hv ih =>
    rw [alt_insert _ hv,ih (hc.sub (subset_insert v C)),alt_delta,card_insert_of_notMem hv]
    · simp [val]
    intro A ha ne
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr ne
    have a := hc (mem_insert_self v C) (mem_insert_of_mem (ha hx))
      (fun h => hv (h.symm ▸ ha hx))
    have n : ¬Ind G (insert v A) :=
      fun i => i (mem_insert_self v A) (mem_insert_of_mem hx) a
    simp [val,n]

lemma Complete.count (hc : Complete G C) : F G C = 2^C.card-C.card := by
  have h : C.powerset.filter (fun T => alt (val G) T ≠ 0) =
      C.powerset \ C.powersetCard 1 := by
    ext T
    rw [mem_filter,mem_sdiff,mem_powerset,mem_powersetCard]
    by_cases sub : T ⊆ C
    · rw [(hc.sub sub).alt_val]
      simp only [sub,true_and]
      omega
    · simp [sub]
  have hsub : C.powersetCard 1 ⊆ C.powerset :=
    fun _ hm => mem_powerset.mpr (mem_powersetCard.mp hm).1
  rw [F,h,card_sdiff_of_subset hsub,card_powerset,powersetCard_one,card_map]

def cost (C : VSet) (l : ℕ → ℕ) : ℕ :=
  2^C.card-C.card + 2^(C.card-1) * ∑ i ∈ C, (2^l i-1)

def payoff (C D : VSet) : ℕ :=
  if D = ∅ then 2^C.card-C.card else if D.card = 1 then 2^(C.card-1) else 0

lemma sum_payoff (C I : VSet) (p : ℕ → ℕ) (into : ∀ i ∈ I, p i ∈ C) :
    ∑ R ∈ I.powerset, payoff C (R.image p) = cost C (sizes I p) := by
  rw [sum_images C I p into]
  let L := insert (∅:VSet) (Singles C)
  have sub : L ⊆ C.powerset := by
    refine insert_subset (mem_powerset.mpr (empty_subset _)) ?_
    intro T h
    obtain ⟨i,hi,rfl⟩ := singles_mem.mp h
    exact mem_powerset.mpr (singleton_subset_iff.mpr hi)
  rw [←sum_subset sub]
  · unfold L
    rw [sum_insert (by simp [Singles]),sum_singles,cost,mul_sum]
    simp [payoff,mul_comm]
  · intro D hD h
    have ne : D ≠ ∅ := fun e => h (mem_insert.mpr (Or.inl e))
    have big : D.card ≠ 1 := by
      intro e
      obtain ⟨i,rfl⟩ := card_eq_one.mp e
      exact h (mem_insert.mpr (Or.inr (singles_mem.mpr
        ⟨i,singleton_subset_iff.mp (mem_powerset.mp hD),rfl⟩)))
    simp [payoff,ne,big]

lemma Groups.complete_fiber (g : Groups G C I p) (hc : Complete G C)
    (R : VSet) (hr : R ∈ I.powerset) : payoff C (R.image p) ≤ fiber G C R := by
  by_cases he : R = ∅
  · simp [he,payoff,hc.count]
  have ne : R.image p ≠ ∅ := by simpa using he
  rw [payoff, ite_eq_right ne]
  split
  · rename_i h
    obtain ⟨v,hv⟩ := card_eq_one.mp h
    have ind : Ind G (R.image p) := by rw [hv]; exact ind_one _ _
    have sub : R.image p ⊆ C := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact g.into _ (mem_powerset.mp hr hi)
    obtain ⟨J,jc,_,ij,e⟩ := get_extension sub ind
    have le := hc.small jc ij
    rw [e] at le
    exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left le C.card)).trans
      (g.fiber_ind (mem_powerset.mp hr) ind)
  · exact Nat.zero_le _

theorem Groups.complete_lower (g : Groups G C I p) (hc : Complete G C) :
    cost C (sizes I p) ≤ F G (C ∪ I) := by
  rw [union_comm, split_F _ g.dis.symm, ← sum_payoff C I p g.into]
  exact sum_le_sum (g.complete_fiber hc)

lemma alt_ignore {f : Poly} {i : ℕ} (hi : i ∈ T)
    (h : ∀ A ⊆ T, f (insert i A) = f A) : alt f T = 0 := by
  have e : alt (fun A => f (insert i A)) (T.erase i) = alt f (T.erase i) :=
    alt_congr fun A ha => h _ (ha.trans (erase_subset i T))
  conv_lhs => rw [←insert_erase hi]
  rw [alt_insert _ (notMem_erase _ _),e,sub_self]

lemma section_leaf {R X : VSet} (ind : Ind G R) (hc : Complete G X)
    (link : ∀ i ∈ R, ∀ v ∈ X, G.Adj i v ↔ p i = v)
    (ne : R ≠ ∅) :
    sectionCoeff G R X = if R.image p = X ∧ X.card = 1 then 1 else 0 := by
  by_cases hx : Ind G X
  · have small := hc.small Subset.rfl hx
    have eval (A : VSet) (ha : A ⊆ R) :
        Ind G (A ∪ X) ↔ ∀ i ∈ A, p i ∉ X := by
      constructor
      · intro h i ai px
        exact h (mem_union_left _ ai) (mem_union_right _ px) ((link i (ha ai) _ px).mpr rfl)
      · intro h a aa b bb adj
        rcases mem_union.mp aa with a₁|a₂ <;> rcases mem_union.mp bb with b₁|b₂
        · exact ind (ha a₁) (ha b₁) adj
        · exact h _ a₁ (((link _ (ha a₁) _ b₂).mp adj).symm ▸ b₂)
        · exact h _ b₁ (((link _ (ha b₁) _ a₂).mp adj.symm).symm ▸ a₂)
        · exact hx a₂ b₂ adj
    by_cases sub : R.image p ⊆ X
    · have pos := card_pos.mpr ((nonempty_iff_ne_empty.mpr ne).image p)
      have im := eq_of_subset_of_card_le sub (by omega)
      rw [ite_eq_left ⟨im, by rw [← im]; have := card_le_card sub; omega⟩, sectionCoeff, alt_delta]
      · simp [val,hx]
      intro A ha hn
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
      have bad : ¬Ind G (A ∪ X) := fun h => (eval _ ha).mp h _ hi (sub (mem_image_of_mem p (ha hi)))
      simp [val,bad]
    · obtain ⟨x,hx',out⟩ := not_subset.mp sub
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
      rw [ite_eq_right (fun h => sub h.1.subset),sectionCoeff]
      apply alt_ignore hi
      intro A ha
      simp only [val,eval A ha, eval (insert i A) (insert_subset hi ha),forall_mem_insert,out,
        not_false_eq_true,true_and]
  · have zero : sectionCoeff G R X = 0 := by
      by_contra h
      exact hx (section_ind h)
    have big : X.card ≠ 1 := by
      intro e
      obtain ⟨i,rfl⟩ := card_eq_one.mp e
      exact hx (ind_one _ _)
    simp [zero,big]

theorem clique_leaves (d : Disjoint C I) (hc : Complete G C) (ind : Ind G I)
    (into : ∀ i ∈ I, p i ∈ C) (link : ∀ i ∈ I, ∀ v ∈ C, G.Adj i v ↔ p i = v) :
    F G (C ∪ I) = cost C (sizes I p) := by
  rw [union_comm,split_F _ d.symm,←sum_payoff C I p into]
  refine sum_congr rfl fun R hR => ?_
  have ri := mem_powerset.mp hR
  by_cases ne : R = ∅
  · simp [ne,hc.count,payoff]
  have nc : R.image p ≠ ∅ := by simpa using ne
  have inc : R.image p ⊆ C := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact into _ (ri hi)
  have h (T : VSet) (ht : T ⊆ C) :
      alt (val G) (R ∪ T) ≠ 0 ↔ R.image p ⊆ T ∧ (R.image p).card = 1 := by
    rw [alt_union _ (d.symm.mono ri ht)]
    change alt (sectionCoeff G R) T ≠ 0 ↔ _
    have u := alt_congr (g := fun X => if R.image p = X ∧ X.card = 1 then 1 else 0)
      (T := T) (fun X sub => section_leaf (ind.sub ri) (hc.sub (sub.trans ht))
        (fun i hi v hv => link i (ri hi) v (ht (sub hv))) ne)
    rw [u]
    simp only [alt,ite_and,mul_ite,mul_zero,sum_ite_eq,mem_powerset]
    split_ifs <;> simp_all only [mul_one,ne_eq,not_false_eq_true,and_self,not_true_eq_false,
      and_false,false_and,one_ne_zero,neg_ne_zero,pow_ne_zero]
  have eq : C.powerset.filter (fun T => alt (val G) (R ∪ T) ≠ 0) =
      if (R.image p).card = 1 then interval (R.image p) C else ∅ := by
    ext T
    rw [mem_filter,mem_powerset]
    split <;> simp only [interval_mem inc,notMem_empty]
    all_goals by_cases t : T ⊆ C
    all_goals first | (rw [h T t]; tauto) | tauto
  rw [fiber,eq,payoff,ite_eq_right nc]
  split
  · rw [interval_card inc,‹(R.image p).card = 1›]
  · rfl

end GraphTerms
