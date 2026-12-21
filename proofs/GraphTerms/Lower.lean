import GraphTerms.Estimate

noncomputable section
open Finset
open scoped Classical
namespace GraphTerms

variable {G : Graph} {C I H V : VSet} {p : ℕ → ℕ}

lemma Groups.near_perfect (g : Groups G C I p) (no : large C I p = ∅)
    (d : Disjoint (C ∪ I) H) (s : Strict G H)
    (con : Conn G ((C ∪ I) ∪ H)) (big : 2 < ((C ∪ I) ∪ H).card)
    {A : VSet} (ah : A ⊆ H) (ind : Ind G A) (e : H.card = 2*A.card+1) :
    Removable G ((C ∪ I) ∪ H) := by
  obtain ⟨f,inj,good⟩ := s.matching ah ind
  have img : A.image f ⊆ H \ A := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact (good _ hi).1
  let B := A ∪ A.image f
  have bh : B ⊆ H := union_subset ah (img.trans sdiff_subset)
  have bp : Paired G B := paired_of_inj disjoint_sdiff inj good
  have eq : (H \ B).card = 1 := by
    rw [card_sdiff_of_subset bh]
    have db : Disjoint A (A.image f) := disjoint_sdiff.mono_right img
    unfold B
    rw [card_union_of_disjoint db,card_image_of_injOn inj]
    omega
  obtain ⟨v,hv⟩ := card_eq_one.mp eq
  have db : Disjoint (H \ B) ((C ∪ I) ∪ B) :=
    disjoint_union_right.mpr ⟨d.symm.mono_left sdiff_subset,disjoint_sdiff.symm⟩
  have cover : (C ∪ I) ∪ H = (H \ B) ∪ ((C ∪ I) ∪ B) := by
    rw [union_left_comm,sdiff_union_of_subset bh]
  have cb : Conn G (H \ B) := by rw [hv];exact conn_one G v
  have non : ((C ∪ I) ∪ B).Nonempty := by
    have size := card_union_of_disjoint db
    rw [←cover,eq] at size
    exact card_pos.mp (by omega)
  exact ((g.all_paired no).union bp (d.mono_right bh)).remove con big cover db non (Or.inr cb)

lemma Groups.with_rest (g : Groups G C I p) (d : Disjoint (C ∪ I) H)
    (s : Strict G H) (pos : H.Nonempty)
    (con : Conn G ((C ∪ I) ∪ H)) (big : 2 < ((C ∪ I) ∪ H).card)
    (nr : ¬ Removable G ((C ∪ I) ∪ H)) :
    Fits ((C ∪ I) ∪ H).card (F G ((C ∪ I) ∪ H) - 1) := by
  let L := large C I p
  let l := sizes I p
  let t := H.card/2
  let w := C.card-L.card
  let b := F G ((C ∪ I) ∪ H)
  have lc : L ⊆ C := large_sub _ _ _
  have cl := card_le_card lc
  obtain ⟨J,jh,_,ij,eq⟩ := get_extension (empty_subset H) (ind_empty G)
  have lt := s.bound pos J jh ij
  have maxj : ∀ A ⊆ H, Ind G A → A.card ≤ J.card := by
    intro A ah ind
    exact (ext_ge (empty_subset _) ah ind).trans_eq eq.symm
  have high : ∀ i ∈ L, 2 ≤ l i := fun _ hi => large_sz hi
  have score := g.score lc high
  rw [g.sum_q] at score
  have low : 2^C.card*(1+qs L l) ≤ F G (C ∪ I) := by
    rw [mul_add,mul_one]
    exact le_trans (Nat.add_le_add (basic_bonus G C)
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))) score
  have bound : 2^(C.card+(H.card-J.card))*(1+qs L l) ≤ b := by
    rw [pow_add,Nat.mul_right_comm]
    exact le_trans (Nat.mul_le_mul_right _ low) (projection d maxj)
  have hsize : ((C ∪ I) ∪ H).card = orderOfGroups L l + 2*w + H.card := by
    rw [card_union_of_disjoint d,g.size]
  have par : H.card = 2*t ∨ H.card = 2*t+1 := by unfold t;omega
  have inc : t+1 ≤ H.card-J.card := by omega
  rw [hsize]
  by_cases ne : L.Nonempty
  · have ste : 2^(w+t) * (2^(L.card+1)*(1+qs L l)) ≤ b := by
      rw [←mul_assoc,←pow_add]
      apply le_trans _ bound
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (by decide)
      unfold w
      omega
    rcases par with h|h
    · obtain ⟨ok,co⟩ := even_cost ne high
      rw [show orderOfGroups L l+2*w+H.card = orderOfGroups L l+2*(w+t) by omega]
      apply ok.pad
      exact le_trans ((Nat.mul_le_mul_left _ co).trans ste) (show b ≤ b-1+2 by omega)
    · obtain ⟨m,ok,co⟩ := odd_cost ne high
      rw [show orderOfGroups L l+2*w+H.card = orderOfGroups L l+1+2*(w+t) by omega]
      apply ok.pad
      exact le_trans ((Nat.mul_le_mul_left _ co).trans ste) (show b ≤ b-1+2 by omega)
  have z := not_nonempty_iff_eq_empty.mp ne
  have ord : orderOfGroups L l = 0 := by simp [orderOfGroups,z]
  have size0 : w = C.card := by simp [w,z]
  have simple : 2^(C.card+(H.card-J.card)) ≤ b := (Nat.le_mul_of_pos_right _
    (show 0 < 1+qs L l by omega)).trans bound
  rcases par with h|h
  · have non : 1 ≤ w+t := by have := card_pos.mpr pos; omega
    have rhs : 2^(w+t-1)*(2^1+2) ≤ b := by
      rw [show (2:ℕ)^1+2=2^2 by decide,←pow_add]
      exact (Nat.pow_le_pow_right (by decide) (by omega)).trans simple
    rw [show orderOfGroups L l+2*w+H.card = (1+1)+2*(w+t-1) by omega]
    exact (fit_one 1).pad _ (rhs.trans (show b ≤ b-1+2 by omega))
  · have more : t+2 ≤ H.card-J.card := by
      by_contra! a
      exact nr (g.near_perfect z d s con big jh ij (by omega))
    have rhs : 2^(w+t)*(2^0+2) ≤ b := by
      apply le_trans (Nat.mul_le_mul_left _ (show (2:ℕ)^0+2 ≤ 2^2 by decide))
      rw [←pow_add]
      exact (Nat.pow_le_pow_right (by decide) (by omega)).trans simple
    rw [show orderOfGroups L l+2*w+H.card = (1+0)+2*(w+t) by omega]
    exact (fit_one 0).pad _ (rhs.trans (show b ≤ b-1+2 by omega))

theorem lower (con : Conn G V) : Fits V.card (F G V) := by
  suffices h : ∀ n : ℕ, ∀ U : VSet, U.card = n → Conn G U → Fits n (F G U) from
    h V.card V rfl con
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V size cv
    subst n
    by_cases big : 2 < V.card
    · by_cases rem : Removable G V
      · exact rem.step cv (fun U lt c => ih _ lt U rfl c)
      obtain ⟨I,ci⟩ := get_critical G V
      obtain ⟨p,g⟩ := ci.groups cv (by omega)
      let C := N G V I
      let H := V \ (C ∪ I)
      have parts : (C ∪ I) ∪ H = V := union_sdiff_of_subset (union_subset (N_sub G V I) ci.1)
      by_cases non : H.Nonempty
      · exact parts ▸ (g.with_rest disjoint_sdiff ci.rest non (by rw [parts];exact cv)
          (by rw [parts];exact big) (by rw [parts];exact rem)).weaken (Nat.sub_le _ _)
      have all : C ∪ I = V := by simpa only [not_nonempty_iff_eq_empty.mp non,union_empty] using parts
      rw [← all] at cv big rem ⊢
      exact g.no_rest cv big rem
    have pos := card_pos.mpr cv.1
    by_cases one : V.card = 1
    · rw [one]
      apply (fit_one 0).weaken
      have := cover_lower (G := G) (W := V) (a := V.card) (fun _ s _ => card_le_card s)
      simpa using this
    have two : V.card = 2 := by omega
    obtain ⟨x,hx⟩ := cv.1
    obtain ⟨y,hy,e⟩ := cv.neighbor (by omega) hx
    have m : ∀ A ⊆ V, Ind G A → A.card ≤ 1 := by
      intro A av a
      by_contra! h
      have eq := eq_of_subset_of_card_le av (by omega)
      subst A
      exact a hx hy e
    have lb := cover_lower m
    rw [two] at lb ⊢
    exact (fit_one 1).weaken lb

end GraphTerms
