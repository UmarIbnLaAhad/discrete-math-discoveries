import Spider.NegativeBinomial

namespace Spider
open Finset
open scoped Classical
noncomputable section

/- The numerical constants are only used in linear inequalities.
   No array of these sizes is constructed. -/
abbrev K : ℕ := 10000000
abbrev L : ℕ := 10000000000000000000
abbrev B : ℕ := 100000000
abbrev J : ℕ := L-1
abbrev threshold : ℕ := (K-1)*L + K*100000000000
abbrev eps : ℚ := 1/1000000000000000
abbrev penalty : ℚ := 16/100000000

lemma K2 : 2 ≤ K := by decide
lemma Lpos : 1 ≤ L := by decide

variable {t j : ℕ}

lemma near_ratio (lo : (K-1)*L ≤ t) (hi : t ≤ threshold)
    (jl : L-B ≤ j) (jh : j < J) :
    99999998 * nb K t (j+1) ≤ 100000000 * nb K t j := by
  have cmp : 99999998*((t:ℚ)+j) ≤ 100000000*((K:ℚ)*((j:ℚ)+1)) := by
    exact_mod_cast (show 99999998*(t+j) ≤ 100000000*(K*(j+1)) by
      unfold threshold at hi; unfold J at jh; unfold K L B at *;omega)
  have e := nb_ratio K2 (show 1 ≤ t from le_trans (by decide) lo) j
  have p := mul_le_mul_of_nonneg_right cmp (nb_nn K2 t j)
  apply le_of_mul_le_mul_left _ (show 0 < (K:ℚ)*(j+1) from mul_pos (k_pos K2) (by positivity))
  linarith only [e,p]

lemma near_peak (lo : (K-1)*L ≤ t) (hi : t ≤ threshold) :
    12500000 * nb K t J ≤ ∑ j ∈ range L, nb K t j := by
  have bound (d : ℕ) (hd : d ≤ 25000000) :
      (100000000 - 2*(d:ℚ)) * nb K t J ≤ 100000000 * nb K t (J-d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have q := ih (by omega)
      have a : L-B ≤ J-(d+1) := by unfold J L B; omega
      have b : J-(d+1) < J := by unfold J L;omega
      have e := near_ratio lo hi a b
      rw [show J-(d+1)+1=J-d by unfold J L;omega] at e
      have u := nb_mono K2 lo Lpos (show J-d < L by unfold J L;omega)
      change nb K t (J-d) ≤ nb K t J at u
      push_cast
      linarith only [q,e,u]
  have piece : ∀ i ∈ range 25000000, nb K t J / 2 ≤ nb K t (L-25000000+i) := by
    intro i hi'
    have h := mem_range.mp hi'
    let d := 25000000-1-i
    have hd : d ≤ 25000000 := by unfold d;omega
    have b := bound d hd
    rw [show J-d = L-25000000+i by unfold J L d;omega] at b
    have r : (d:ℚ) ≤ 25000000 := by exact_mod_cast hd
    have l := mul_le_mul_of_nonneg_right r (nb_nn K2 t J)
    apply (div_le_iff₀ (by decide : (0:ℚ) < 2)).mpr
    linarith only [b,l]
  have h := sum_le_sum piece
  rw [sum_const,card_range,nsmul_eq_mul] at h
  have a : 0 ≤ ∑ j ∈ range (L-25000000), nb K t j :=
    sum_nonneg fun i _ => nb_nn K2 t i
  have eq := sum_range_add (nb K t) (L-25000000) 25000000
  rw [show L-25000000+25000000=L by decide] at eq
  change 25000000 * (nb K t J / 2) ≤ ∑ x ∈ range 25000000, nb K t (L-25000000+x) at h
  have h' : 12500000 * nb K t J ≤ ∑ x ∈ range 25000000, nb K t (L-25000000+x) := by
    convert h using 1
    ring
  rw [eq]
  exact le_add_of_nonneg_of_le a h'

lemma far_ratio (hi : threshold < t) (jl : J ≤ j) (jh : j ≤ J+25600000000) :
    200000001 * nb K t j ≤ 200000000 * nb K t (j+1) := by
  have cmp : 200000001*((K:ℚ)*((j:ℚ)+1)) ≤ 200000000*((t:ℚ)+j) := by
    exact_mod_cast (show 200000001*(K*(j+1)) ≤ 200000000*(t+j) by
      unfold threshold at hi; unfold J at jl jh; unfold K L at *;omega)
  have e := nb_ratio K2 (show 1 ≤ t from Nat.succ_le_of_lt
    (lt_of_le_of_lt (Nat.zero_le _) hi)) j
  have p := mul_le_mul_of_nonneg_right cmp (nb_nn K2 t j)
  apply le_of_mul_le_mul_left _ (show 0 < (K:ℚ)*(j+1) from mul_pos (k_pos K2) (by positivity))
  linarith only [e,p]

lemma far_peak (hi : threshold < t) : (2:ℚ)^128 * nb K t J ≤ 1 := by
  have gain (a d : ℕ) (ha : J ≤ a) (h : a+d ≤ J+25600000000) :
      (200000000 + (d:ℚ))*nb K t a ≤ 200000000 * nb K t (a+d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have u := ih (by omega)
      have v := far_ratio hi (show J ≤ a+d by omega) (by omega)
      have w := mul_nonneg (Nat.cast_nonneg (α := ℚ) d) (nb_nn K2 t a)
      rw [←Nat.add_assoc]
      push_cast
      linarith only [u,v,w]
  have grew (i : ℕ) (small : i ≤ 128) :
      (2:ℚ)^i * nb K t J ≤ nb K t (J+200000000*i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := gain (J+200000000*i) 200000000 (by omega) (by omega)
      change (200000000 + 200000000) * nb K t (J+200000000*i) ≤
        200000000 * nb K t (J+200000000*i+200000000) at h
      rw [pow_succ, Nat.mul_succ, ←Nat.add_assoc]
      linarith only [h, ih (by omega)]
  exact (grew 128 le_rfl).trans (nb_one K2 t _)

/-- Beyond the cutoff, even the sum of the first L masses is tiny. -/
theorem far_bound (hi : threshold < t) :
    ∑ j ∈ range L, nb K t j ≤ eps := by
  have lo : (K-1)*L ≤ t := by unfold threshold at hi;omega
  have s := sum_le_sum (s := range L) (f := nb K t) (g := fun _ => nb K t J)
    (fun _ h => nb_mono K2 lo Lpos (mem_range.mp h))
  rw [sum_const,card_range,nsmul_eq_mul] at s
  have h := far_peak hi
  unfold L at s
  unfold eps
  norm_num only [Nat.cast_ofNat] at s
  norm_num at h
  linarith only [s,h]

end
end Spider
