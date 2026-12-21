import OeisA380328.HundredFiveMaster
import Cold.Eleven
import Cold.Finite
import Cold.Dense
import Cold.SmallData
import Cold.Cover13
import Cold.Cover19
import Cold.Cover53
import Cold.Cover130

/-!
The initial stabilizer condition and its application to Shen Xin's
Theorem 20, aiXiv:2612.07500v2, for primes p ≥ 421.
No claim about arbitrary moduli is made here.
-/
namespace Cold
open OeisA380328

variable {p B S : Nat}

theorem odd105 (hp : IsPrime p) (big : 421 ≤ p) : 105*p%2 = 1 := by
  have co := good_unit hp big (show good 130 2 by decide)
  have e : 105*p%2 ≠ 0 :=
    fun h => by have := co.eq_one_of_dvd (Nat.dvd_of_mod_eq_zero h);omega
  omega

theorem start (hp : IsPrime p) (big : 421 ≤ p) : Holds (105*p) 11 := by
  have odd := odd105 hp big
  have le : 64 < 105*p := by omega
  have he := stabilize_eleven le odd (small_clean hp big factor_ok 11 (by decide))
    (good_unit hp big (by decide)) (good_unit hp big (by decide))
    (good_unit hp big (by decide)) (good_unit hp big (by decide)) (good_unit hp big (by decide))
  intro v hv
  have pow (j : Nat) (lt : 2^j < 105*p) : IsStabilizer (105*p) (2^j) := by
    have t := isStabilizer_pow (by omega) (isStabilizer_two (by omega : 3 ≤ 105*p) odd) j
    rwa [Nat.mod_eq_of_lt lt] at t
  have chk : allLt 12 (fun r => decide
      (¬ good 11 r ∨ r=1 ∨ r=2 ∨ r=4 ∨ r=8 ∨ r=11)) = true := by decide
  have h := allLt_spec chk v (by have := hv.2.1;omega)
  rw [decide_eq_true_eq] at h
  rcases h with h|rfl|rfl|rfl|rfl|rfl
  · exact (h hv).elim
  · exact pow 0 (by omega)
  · exact pow 1 (by omega)
  · exact pow 2 (by omega)
  · exact pow 3 (by omega)
  · exact he

theorem upgrade (hp : IsPrime p) (big : 421 ≤ p) {g : Cover}
    (ok : g.valid B S = true) (lim : S ≤ 130) (known : Holds (105*p) B) :
    Holds (105*p) S := by
  intro v hv
  have small : good 130 v := ⟨hv.1,Nat.le_trans hv.2.1 lim,hv.2.2⟩
  have sv := small_clean hp big factor_ok v small
  have cv := good_unit hp big small
  have le := small.2.1
  apply isStabilizer_of_coset_bound (by omega) sv small.1 (by omega) cv
  intro x hx _ _
  obtain ⟨h,hs,t⟩ := Cover.hit ok known (by omega) (odd105 hp big) hx
  exact ⟨h,hs,Nat.le_trans (Nat.mul_le_mul_right _ hv.2.1) t⟩

theorem cold_start_105 (hp : IsPrime p) (big : 421 ≤ p) : HasColdStart105 p 130 := by
  have h13 := upgrade hp big ok13 (by decide) (start hp big)
  have h19 := upgrade hp big ok19 (by decide) h13
  have h53 := upgrade hp big ok53 (by decide) h19
  have h130 := upgrade hp big ok130 (by decide) h53
  intro x a b c
  have co : Nat.Coprime x (105*p) := c
  exact h130 x ⟨a,b,Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_right 105 p) co⟩

theorem full_105 (hp : IsPrime p) (big : 421 ≤ p) :
    ∀ a, 1 ≤ a → a < 105*p → Nat.gcd a (105*p) = 1 → InCleanClosure (105*p) a :=
  inCleanClosure_full_of_105p_of_cold_start hp big (cold_start_105 hp big)

theorem divisibility (n q p : Nat) (hn : 1 ≤ n) (h3 : 3 ∣ 2*n-1)
    (valid : IsValidPeriod n q) (hp : IsPrime p) (big : 421 ≤ p) (half : q/2=105*p) :
    ∀ r, IsPrime r → r ∣ 2*n-1 → r ≤ 2*q → r ∣ q :=
  divisibility_of_105p_of_cold_start n q p hn h3 valid hp big half (cold_start_105 hp big)


/-- The small cases use independent finite witnesses for the least missing unit. -/
theorem every_105 (hp : IsPrime p) (lo : 7 < p) :
    ∀ a, 1 ≤ a → a < 105*p → Nat.gcd a (105*p) = 1 → InCleanClosure (105*p) a := by
  rcases (show p ≤ 420 ∨ 421 ≤ p by omega) with h|h
  · exact finite_full hp lo h
  exact full_105 hp h

theorem all_shifts (n q p : Nat) (hn : 1 ≤ n) (h3 : 3 ∣ 2*n-1)
    (valid : IsValidPeriod n q) (hp : IsPrime p) (lo : 7 < p) (half : q/2=105*p) :
    ∀ r, IsPrime r → r ∣ 2*n-1 → r ≤ 2*q → r ∣ q := by
  apply divisibility_of_full_clean_closure n q hn h3 valid
  rw [half]
  exact every_105 hp lo

/-- This subfamily satisfies UPD1. For p above 420 such a shift is
never the *least* valid shift, even when it is valid. -/
theorem answer (n q p : Nat) (hn : 1 ≤ n) (minim : IsB n q)
    (hp : IsPrime p) (lo : 7 < p) (half : q/2=105*p) :
    MaximalDivisor n q ∧ p ≤ 420 := by
  have h3 : 3 ∣ 2*n-1 := by
    apply Classical.byContradiction
    intro no
    exact minim.2 2 (by decide) (by omega) (isB_two_of_not_dvd_three n hn no).1
  have dp := all_shifts n q p hn h3 minim.1 hp lo half
  have st := (isB_properties_of_divisibility n q hn h3 minim dp).2.2.2
  rw [half] at st
  obtain ⟨r,rp,dv,nd,le⟩ := st 105 (Nat.dvd_mul_right 105 p) (by omega)
  have rt := (prime_dvd_mul rp dv).resolve_left nd
  have eq := (hp.2 r rt).resolve_left (fun e => by have := rp.1;omega)
  exact ⟨to_maximal hn h3 minim dp,by omega⟩

#print axioms cold_start_105
#print axioms full_105
#print axioms all_shifts
#print axioms answer
#print axioms OeisA380328.T_spec
end Cold
