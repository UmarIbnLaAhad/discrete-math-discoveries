module
public import Dense50.AdjacentFactor
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A maximum argument with the normalization (2^j l)^(1-u).
The cutoff j is chosen separately for each l, but the final constant
does not depend on l. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section
namespace Dense50

def AdjacentRecurrence (B : ℕ → ℝ → ℝ) (A q : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/10 → ∀ j : ℕ, 1 ≤ j → ∀ l : ℝ, 0 < l →
    B j l ≤ (1+2*δ)/3 * B (j+1) l + 2*(1-δ)/3 * B (j-1) l +
        A/δ^q * (2:ℝ)^j * l

private lemma adjacent_compare {u δ x E c y a b : ℝ}
    (hu : 0 < u) (hδ : 0 < δ) (hδ' : δ < 1/10)
    (hx : 0 < x) (hx' : x ≤ 1) (he : 0 ≤ E)
    (h : y ≤ (1+2*δ)/3 * a + 2*(1-δ)/3 * b + E*x)
    (ha : a ≤ c*(2*x)^(1-u)) (hb : b ≤ c*(1/2*x)^(1-u)) :
    y ≤ (adjacentFactor u δ * c + E) * x^(1-u) := by
  have p : x ≤ x^(1-u) := by
    refine (Real.rpow_one x).symm.le.trans ?_
    exact Real.rpow_le_rpow_of_exponent_ge hx hx' (by linarith)
  have e := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (1+2*δ)/3))
    (mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 2*(1-δ)/3)))
      (mul_le_mul_of_nonneg_left p he)
  refine h.trans (e.trans_eq ?_)
  unfold adjacentFactor
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx.le,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hx.le]
  ring

private lemma adjacent_constant {A q u : ℝ} (ha : 0 < A) (hq : 0 < q)
    (hu : 0 < u) (hu' : u < 1/2) :
    1 ≤ (1 + 32*A*(100:ℝ)^q)/u^(1+q) ∧
    A/(u/100)^q ≤ (u/32) * ((1 + 32*A*(100:ℝ)^q)/u^(1+q)) := by
  constructor
  · rw [le_div_iff₀ (by positivity),one_mul]
    exact (Real.rpow_le_one hu.le (by linarith) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [Real.div_rpow hu.le (by norm_num), Real.rpow_add hu, Real.rpow_one]
    field_simp
    linarith

/-- A fixed-scale upper bound, using only the two boundary conditions
and the recurrence with the single value δ = u/100. -/
theorem adjacent_single {b : ℕ → ℝ} {E l u K : ℝ}
    (hl : 0 < l) (hu : 0 < u) (hu' : u < 1/2) (he : 0 ≤ E)
    (hK : 1 ≤ K) (hk : E ≤ (u/32)*K)
    (zero : b 0 = 0) (cap : ∀ j, b j ≤ 1)
    (step : ∀ j : ℕ, 1 ≤ j →
      b j ≤ (1+2*(u/100))/3 * b (j+1) + 2*(1-u/100)/3 * b (j-1) +
         E * (2:ℝ)^j * l) :
    ∀ j : ℕ, b j ≤ K*((2:ℝ)^j*l)^(1-u) := by
  let x (j : ℕ) := (2:ℝ)^j*l
  let ratio (j : ℕ) := b j / (x j)^(1-u)
  have xp (j : ℕ) : 0 < x j := by unfold x; positivity
  have yp (j : ℕ) : 0 < (x j)^(1-u) := Real.rpow_pos_of_pos (xp _) _
  have base (j : ℕ) (hj : 1 ≤ x j) : ratio j ≤ 1 := by
    unfold ratio
    rw [div_le_iff₀ (yp _),one_mul]
    exact (cap j).trans (Real.one_le_rpow hj (by linarith))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/l) (by norm_num : (1:ℝ) < 2)
  have out (j : ℕ) (hj : n ≤ j) : ratio j ≤ 1 :=
    base _ (((div_lt_iff₀ hl).mp hn).le.trans (mul_le_mul_of_nonneg_right
       (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj) hl.le))
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image (Finset.range (n+1)) ratio
    (by exact ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩)
  have max_bound (j : ℕ) : ratio j ≤ 1 ∨ ratio j ≤ ratio i := by
    rcases le_total n j with hj|hj
    · exact .inl (out j hj)
    · exact .inr (hmax j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  have main : ratio i ≤ K := by
    by_contra! hbad
    have h1 : 1 < ratio i := hK.trans_lt hbad
    have hpos : 0 < ratio i := zero_lt_one.trans h1
    have small : x i ≤ 1 := le_of_not_gt (fun h => h1.not_ge (base i h.le))
    have m (j : ℕ) : b j ≤ ratio i * (x j)^(1-u) := by
      rw [← div_le_iff₀ (yp j)]
      exact (max_bound j).elim (fun a => a.trans h1.le) id
    have hi : 1 ≤ i := by
      by_contra! hy
      have hzero : i = 0 := by omega
      rw [hzero] at h1
      norm_num [ratio,zero] at h1
    have eq1 : x (i+1) = 2*x i := by unfold x; rw [pow_succ']; ring
    have eq2 : x (i-1) = 1/2*x i := by
      have eq : (2:ℝ)^i = 2*(2:ℝ)^(i-1) := by
        rw [← pow_succ', Nat.sub_add_cancel hi]
      unfold x
      rw [eq]
      ring
    have st := step i hi
    rw [mul_assoc E] at st
    change b i ≤ _ + E * x i at st
    have a := m (i+1)
    have c := m (i-1)
    rw [eq1] at a
    rw [eq2] at c
    have e := adjacent_compare hu (by positivity : (0:ℝ) < u/100)
      (by linarith) (xp i) small he st a c
    have d : ratio i ≤ adjacentFactor u (u/100)*ratio i + E :=
      (div_le_iff₀ (yp i)).mpr e
    have z := mul_le_mul_of_nonneg_right (adjacent_contraction hu hu') hpos.le
    linarith only [d,z,hk,mul_lt_mul_of_pos_left hbad (show 0 < u/32 by positivity)]
  intro j
  exact (div_le_iff₀ (yp j)).mp
    (show ratio j ≤ K from (max_bound j).elim (fun a => a.trans hK) (fun a => a.trans main))

/-- Explicit constants in the near-linear power estimate. -/
theorem adjacent_explicit {B : ℕ → ℝ → ℝ} {A q : ℝ}
    (ha : 0 < A) (hq : 0 < q)
    (zero : ∀ l : ℝ, 0 < l → B 0 l = 0)
    (cap : ∀ j : ℕ, ∀ l : ℝ, 0 < l → B j l ≤ 1)
    (rec : AdjacentRecurrence B A q)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1/2) {l : ℝ} (hl : 0 < l) (j : ℕ) :
    B j l ≤ (1+32*A*(100:ℝ)^q)/u^(1+q) * ((2:ℝ)^j*l)^(1-u) := by
  obtain ⟨hk,hk'⟩ := adjacent_constant ha hq hu hu'
  refine adjacent_single (b := fun n => B n l) hl hu hu' (by positivity)
      hk hk' (zero l hl) (fun n => cap n l hl) ?_ j
  intro i hi
  exact rec (u/100) (by positivity) (by linarith) i hi l hl

/-- Uniformity in the small parameter, the spread and the batch index. -/
theorem adjacent_power {B : ℕ → ℝ → ℝ} {A q : ℝ}
    (ha : 0 < A) (hq : 0 < q)
    (zero : ∀ l : ℝ, 0 < l → B 0 l = 0)
    (cap : ∀ j : ℕ, ∀ l : ℝ, 0 < l → B j l ≤ 1)
    (rec : AdjacentRecurrence B A q) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ u : ℝ, 0 < u → u < c →
      ∀ l : ℝ, 0 < l → ∀ j : ℕ,
      B j l ≤ C/u^(1+q) * ((2:ℝ)^j*l)^(1-u) := by
  exact ⟨1/2,by norm_num,1+32*A*(100:ℝ)^q,by positivity,
    fun _ hu hu' _ hl j => adjacent_explicit ha hq zero cap rec hu hu' hl j⟩

#print axioms adjacent_contraction
#print axioms adjacent_explicit
#print axioms adjacent_power

end Dense50
