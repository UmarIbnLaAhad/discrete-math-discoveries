import Cold.Interval

namespace Cold
open OeisA380328

def smallHit (w m r : Nat) :=
  let e := field 24 w (m*(m-1)/2+r)
  let a := e%256
  let b := e/256%256
  let c := e/65536
  decide (r=0 ∨ (good (m-1) a ∧ good (m-1) b ∧ c ≤ 3 ∧ (a*b+c*r)%m = 0))

def validSmall (w : Nat) :=
  allLt 131 fun m => decide (m ≤ 1 ∨ Nat.gcd m 105 ≠ 1) || allLt m (smallHit w m)

variable {p m u w : Nat}

theorem good_unit (hp : IsPrime p) (big : 421 ≤ p) (g : good 130 m) :
    Nat.Coprime m (105*p) := by
  obtain ⟨pm,bm,co⟩ := g
  have my : Nat.Coprime m p := by
    rcases hp.2 _ (Nat.gcd_dvd_right m p) with h|h
    · exact h
    · have := Nat.le_of_dvd pm (Nat.gcd_dvd_left m p);omega
  exact Nat.Coprime.mul_right co my

theorem small_clean (hp : IsPrime p) (big : 421 ≤ p) (ok : validSmall w = true)
    (m : Nat) (h : good 130 m) : InCleanClosure (105*p) m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have co := good_unit hp big h
    obtain ⟨pm,bm,gcd⟩ := h
    by_cases one : m = 1
    · rw [one]; exact InCleanClosure.one
    have check := allLt_spec ok m (by omega)
    rw [Bool.or_eq_true,decide_eq_true_eq] at check
    have any := check.resolve_left (by omega)
    let u := 105*p
    have hit := allLt_spec any (u%m) (Nat.mod_lt _ pm)
    have nz : u%m ≠ 0 := fun e => one (co.eq_one_of_dvd (Nat.dvd_of_mod_eq_zero e))
    rw [smallHit,decide_eq_true_eq] at hit
    let e := field 24 w (m*(m-1)/2+(u%m))
    let a := e%256
    let b := e/256%256
    let c := e/65536
    obtain ⟨pa,pb,cc,mod⟩ := hit.resolve_left nz
    change good (m-1) a at pa
    change good (m-1) b at pb
    obtain ⟨aa,ab,ac⟩ := pa
    obtain ⟨ba,bb,bc⟩ := pb
    have ca := ih a (by omega) ⟨aa,by omega,ac⟩
    have cb := ih b (by omega) ⟨ba,by omega,bc⟩
    have small : a*b < u := by
      have := Nat.mul_lt_mul_of_lt_of_lt (show a < 130 by omega) (show b < 130 by omega)
      unfold u
      omega
    have clean : InCleanClosure u (a*b) := by
      have pos := Nat.mul_le_mul aa ba
      have t := InCleanClosure.of_mul ca cb (by unfold u at *;omega)
        (by rw [Nat.mod_eq_of_lt small];omega)
      rwa [Nat.mod_eq_of_lt small] at t
    have dvd : m ∣ a*b+c*u := by
      apply Nat.dvd_of_mod_eq_zero
      rw [←Nat.add_mod_mod,←Nat.mul_mod_mod c u m,Nat.add_mod_mod]
      exact mod
    have mu : m < u := by unfold u;omega
    have step := InCleanClosure.of_dvd clean cc dvd (by rw [Nat.mod_eq_of_lt mu];omega)
    rwa [Nat.mod_eq_of_lt mu] at step

end Cold
