import Ding.Bounds

namespace Ding

/-- Number of occurrences of symbol a in the interval [i,i+n). -/
def count (u : ℕ → ℕ) (a i n : ℕ) : ℤ :=
  ∑ t ∈ Finset.range n, if u (i+t) = a then (1:ℤ) else 0

/-- Number of distinct binary Parikh vectors over all starting positions. -/
noncomputable def abelian (u : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Set.range (fun i => (count u 0 i n, count u 1 i n))).ncard

theorem ivt_up (f : ℕ → ℤ) (step : ∀ i, f (i+1) ≤ f i + 1)
    {a b : ℕ} (hab : a ≤ b) {t : ℤ} (ha : f a ≤ t) (hb : t ≤ f b) :
    ∃ i, f i = t := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact ⟨0,by omega⟩
  | succ b ih =>
    by_cases h : f (b+1) = t
    · exact ⟨b+1,h⟩
    have lt : a ≠ b+1 := by intro e; subst a; omega
    have := step b
    exact ih (by omega) (by omega)

theorem ivt (f : ℕ → ℤ) (step : ∀ i, f (i+1) ≤ f i + 1 ∧ f i ≤ f (i+1) + 1)
    {a b : ℕ} {t : ℤ} (ha : f a ≤ t) (hb : t ≤ f b) : ∃ i, f i = t := by
  rcases le_total a b with h|h
  · exact ivt_up f (fun i => (step i).1) h ha hb
  obtain ⟨i,hi⟩ := ivt_up (fun k => -f k) (fun i => by have := step i; omega)
    h (neg_le_neg hb) (neg_le_neg ha)
  exact ⟨i,neg_injective hi⟩

theorem count_step (i n : ℕ) :
    count nu 1 (i+1) n ≤ count nu 1 i n + 1 ∧ count nu 1 i n ≤ count nu 1 (i+1) n + 1 := by
  have h : count nu 1 i n + (if nu (i+n) = 1 then (1:ℤ) else 0) =
      (if nu i = 1 then (1:ℤ) else 0) + count nu 1 (i+1) n := by
    have eq := Finset.sum_range_add (fun t => if nu (i+t) = 1 then (1:ℤ) else 0) 1 n
    rw [Nat.add_comm 1 n, Finset.sum_range_succ] at eq
    simpa only [count, Nat.add_assoc, Finset.sum_range_one, Nat.add_zero] using eq
  split_ifs at h <;> omega

theorem count_weights (i n : ℕ) :
    count nu 0 i n + count nu 1 i n = n ∧
    plus.Z i n = 12*count nu 1 i n - 7*n ∧
    minus.Z i n = -(12*count nu 1 i n - 7*n) := by
  induction n with
  | zero => simp [count, Scale.Z]
  | succ n ih =>
    have dz : plus.z (st (i+n)) = 12*(nu (i+n):ℤ)-7 := rfl
    have dn : minus.z (st (i+n)) = -(12*(nu (i+n):ℤ)-7) := rfl
    simp only [Scale.Z, count, Finset.sum_range_succ, win_succ, dz, dn] at ih ⊢
    have h : nu (i+n) = 0 ∨ nu (i+n) = 1 := by have := nu_binary (i+n); omega
    rcases h with h|h <;> simp only [h] <;> norm_num at ih ⊢ <;> omega

theorem extrema (i n : ℕ) :
    count nu 1 (minus.winner n) n ≤ count nu 1 i n ∧
    count nu 1 i n ≤ count nu 1 (plus.winner n) n := by
  have hi := plus.Z_le i n
  have lo := minus.Z_le i n
  unfold Scale.top at hi lo
  have := count_weights i n
  have := count_weights (plus.winner n) n
  have := count_weights (minus.winner n) n
  omega

theorem abelian_formula (n : ℕ) :
    12*(abelian nu n : ℤ) = plus.top n + minus.top n + 12 := by
  let l := count nu 1 (minus.winner n) n
  let u := count nu 1 (plus.winner n) n
  let g := fun t : ℤ => ((n:ℤ)-t, t)
  have hg : Function.Injective g := fun _ _ h => congrArg Prod.snd h
  have eq : Set.range (fun i => (count nu 0 i n, count nu 1 i n)) =
      g '' (↑(Finset.Icc l u) : Set ℤ) := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨count nu 1 i n, Finset.mem_Icc.mpr (extrema i n), ?_⟩
      exact Prod.ext (sub_eq_of_eq_add (count_weights i n).1.symm) rfl
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨a,b⟩ := Finset.mem_Icc.mp ht
      obtain ⟨i,hi⟩ := ivt (fun k => count nu 1 k n) (fun k => count_step k n) a b
      subst t
      exact ⟨i, Prod.ext (sub_eq_of_eq_add (count_weights i n).1.symm).symm rfl⟩
  have lu : l ≤ u := (extrema (plus.winner n) n).1
  rw [abelian,eq,Set.ncard_image_of_injective _ hg,Set.ncard_coe_finset,
    Int.card_Icc_of_le l u (by omega)]
  unfold l u Scale.top
  have := count_weights (plus.winner n) n
  have := count_weights (minus.winner n) n
  omega

end Ding
