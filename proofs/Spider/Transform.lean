import Spider.NegativeBinomial
import Spider.Race

namespace Spider
open Finset
open scoped Classical
noncomputable section

variable {k m t : ℕ} {a : State k} {i : Fin k} {g : ℕ → ℚ}

def smooth (a : State k) (i : Fin k) (m t : ℕ) (g : ℕ → ℚ) : ℚ :=
  ∑ j ∈ range m, nb k t j * race (put a i (m-j)) i g

lemma smooth_zero (a : State k) (i : Fin k) (m : ℕ) (hm : 0 < m) (g : ℕ → ℚ) :
    smooth a i m 0 g = race (put a i m) i g := by
  simp [smooth,ite_mul,hm]

lemma cut_put_eq (a : State k) (i : Fin k) (m : ℕ) :
    cut (put a i m) i = put a i (m-1) := by
  funext j
  by_cases h : j = i <;> simp [cut,put,h]

lemma cut_comm (a : State k) {i b : Fin k} (d : b ≠ i) (m : ℕ) :
    cut (put a i m) b = put (cut a b) i m := by
  funext j
  by_cases h : j = i
  · subst j; simp [cut,put,d.symm]
  · simp [cut,put,d,h]

lemma race_other (live : ∃ b, b ≠ i ∧ 0 < a b) (m : ℕ) (pos : 0 < m) (g : ℕ → ℚ) :
    (k:ℚ) * race (put a i m) i g - race (put a i (m-1)) i g =
    ∑ b ∈ univ.erase i, race (put (cut a b) i m) i g := by
  obtain ⟨b,d,ab⟩ := live
  have big : 1 < (active (put a i m)).card := one_lt_card_iff.mpr
    ⟨b,i,by simp [put,d,ab],by simpa using pos,d⟩
  rw [race_all big,←add_sum_erase _ _ (mem_univ i),cut_put_eq,add_sub_cancel_left]
  exact sum_congr rfl fun j hj => by rw [cut_comm a (mem_erase.mp hj).1]

lemma smooth_step (hk : 2 ≤ k) (hg : g 0 = 0) (live : ∃ b, b ≠ i ∧ 0 < a b)
    (hm : 0 < m) (t : ℕ) :
    ((k:ℚ)-1) * smooth a i m t g = ∑ b ∈ univ.erase i, smooth (cut a b) i m (t+1) g := by
  cases m with
  | zero => omega
  | succ m =>
    have h := nb_balance hk t m (fun j => race (put a i (m+1-j)) i g)
    have z : race (put a i (m+1-(m+1))) i g = 0 :=
      race_zero hg (by simp)
    rw [z,mul_zero,add_zero] at h
    unfold smooth
    rw [← h,sum_comm (s := univ.erase i)]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [show m+1-(j+1) = m+1-j-1 by omega, race_other live _ (by omega), mul_sum]

lemma smooth_stop (dead : ∀ b, b ≠ i → a b = 0) (m t : ℕ) (g : ℕ → ℚ) :
    smooth a i m t g = ∑ j ∈ range m, nb k t j * g (m-j) := by
  refine sum_congr rfl fun j _ => ?_
  have small : (active (put a i (m-j))).card ≤ 1 := by
    have sub : active (put a i (m-j)) ⊆ {i} := by
      intro b hb
      by_contra h
      have d := mt mem_singleton.mpr h
      simp [put,d,dead b d] at hb
    exact (card_le_card sub).trans (by simp)
  rw [race_stop small,put_same]

lemma smooth_le (hk : 2 ≤ k) (hg : ∀ n, g n ≤ 1) (a : State k) (i : Fin k) (m t : ℕ) :
    smooth a i m t g ≤ ∑ j ∈ range m, nb k t j := by
  exact sum_le_sum fun j _ => mul_le_of_le_one_right (nb_nn hk t j) (race_le_one hg _ _)

lemma extend_bound {m T : ℕ} {err : ℚ} (hk : 2 ≤ k) (hm : 0 < m)
    (hg : g 0 = 0) (bounded : ∀ n, g n ≤ 1)
    (terminal : ∀ t, (k-1)*m ≤ t → t ≤ T → (∑ j ∈ range m, nb k t j * g (m-j)) ≤ err)
    (far : ∀ t, T < t → (∑ j ∈ range m, nb k t j) ≤ err)
    (a : State k) (i : Fin k) (t : ℕ) (own : a i = m) (enough : k*m ≤ t + mass a) :
    smooth a i m t g ≤ err := by
  suffices h : ∀ d (a : State k) (t : ℕ), a i = m → k*m ≤ t + mass a → T < t+d →
      smooth a i m t g ≤ err from h (T+1) a t own enough (by omega)
  intro d
  induction d with
  | zero =>
    intro s u _ _ c
    exact (smooth_le hk bounded s i m u).trans (far u (by omega))
  | succ d ih =>
    intro s u si en c
    by_cases big : T < u
    · exact (smooth_le hk bounded s i m u).trans (far _ big)
    by_cases live : ∃ b, b ≠ i ∧ 0 < s b
    · apply le_of_mul_le_mul_left _ (k_big hk)
      rw [smooth_step hk hg live hm]
      have small : ∀ b ∈ univ.erase i, smooth (cut s b) i m (u+1) g ≤ err := by
        intro b hb
        have ne := (mem_erase.mp hb).1
        have loss : mass s ≤ mass (cut s b) + 1 := by
          by_cases hit : b ∈ active s
          · rw [mass_cut hit]
          · rw [cut_inactive hit];omega
        exact ih _ _ (by rw [cut_other _ ne.symm,si]) (by omega) (by omega)
      have z := sum_le_sum small
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,
          Fintype.card_fin,Nat.cast_sub (by omega),Nat.cast_one] at z
      exact z
    · push Not at live
      have dead : ∀ b, b ≠ i → s b = 0 := fun b ne => Nat.eq_zero_of_le_zero (live _ ne)
      have ms : mass s = m := by
        rw [mass,sum_eq_single_of_mem i (mem_univ i) (fun b _ ne => dead b ne),si]
      rw [smooth_stop dead]
      apply terminal _ _ (le_of_not_gt big)
      rw [Nat.sub_mul,one_mul]
      omega

end
end Spider
