import Spider.Race

namespace Spider
open Finset
open scoped Classical
noncomputable section

variable {k : ℕ} {a : State k} {i : Fin k}

def prize (m : ℕ) : ℚ := if m = 0 then 0 else 1

lemma unique_arm (pos : 0 < mass a) (sm : (active a).card ≤ 1) :
    ∃ i, 0 < a i ∧ ∀ j, j ≠ i → a j = 0 := by
  obtain ⟨i,hi⟩ := mass_pos.mp pos
  refine ⟨i,mem_active.mp hi,fun j ne => ?_⟩
  by_contra! h
  exact ne (card_le_one.mp sm _ (mem_active.mpr (by omega)) _ hi)

lemma prize_total (a : State k) (pos : 0 < mass a) : ∑ i, race a i prize = 1 := by
  induction a using state_induction with
  | base a h =>
    obtain ⟨i,ai,u⟩ := unique_arm pos h
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · rw [race_stop h]
      simp [prize,ai.ne']
    · intro j _ ne
      rw [race_stop h,u j ne]
      rfl
  | step a h ih =>
    have t : 0 < ((active a).card:ℚ) := by exact_mod_cast (show 0 < (active a).card by omega)
    apply mul_left_cancel₀ t.ne'
    rw [mul_sum]
    simp_rw [race_mul h]
    rw [sum_comm]
    have e (j) (hj : j ∈ active a) : ∑ i, race (cut a j) i prize = 1 :=
      ih _ hj (by have := mass_cut hj; have := active_le_mass a; omega)
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul]

lemma race_perm (e : Equiv.Perm (Fin k)) (a : State k) (i : Fin k) (g : ℕ → ℚ) :
    race (a ∘ e) i g = race a (e i) g := by
  induction a using state_induction with
  | base a h =>
    have small : (active (a ∘ ⇑e)).card ≤ 1 := by
      refine card_le_one.mpr (fun u hu v hv => e.injective ?_)
      exact card_le_one.mp h _ (by simpa using hu) _
        (by simpa using hv)
    rw [race_stop small,race_stop h]
    rfl
  | step a h ih =>
    have big : 1 < (active (a ∘ ⇑e)).card := by
      obtain ⟨u,v,hu,hv,ne⟩ := one_lt_card_iff.mp h
      exact one_lt_card_iff.mpr ⟨e.symm u,e.symm v,by simpa using hu,
        by simpa using hv,fun h => ne (e.symm.injective h)⟩
    have eq (j : Fin k) : cut (a ∘ ⇑e) j = cut a (e j) ∘ ⇑e := by
      funext b
      simp [cut,put]
    have im : (active (a ∘ ⇑e)).image e = active a := by
      ext j
      simp
      exact ⟨by rintro ⟨u,hu,rfl⟩; exact hu, fun h => ⟨e.symm j, by simpa, e.apply_symm_apply j⟩⟩
    rw [race_step big, race_step h, ←im,card_image_of_injective _ e.injective,
      sum_image (fun _ _ _ _ h => e.injective h)]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [eq]
    exact ih _ (by simpa using hj)

lemma prize_uniform (k l : ℕ) (i : Fin k) (hl : 0 < l) :
    (k:ℚ) * race (full k l) i prize = 1 := by
  have pos : 0 < mass (full k l) := mass_pos.mpr ⟨i,mem_active.mpr hl⟩
  have eq (j : Fin k) : race (full k l) j prize = race (full k l) i prize := by
    have t := race_perm (Equiv.swap j i) (full k l) j prize
    rw [Equiv.swap_apply_left] at t
    exact t
  have s := prize_total _ pos
  rw [sum_congr (s₁ := univ) rfl (fun j _ => eq j),sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at s
  exact s

end
end Spider
