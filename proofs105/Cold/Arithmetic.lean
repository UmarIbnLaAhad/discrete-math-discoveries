import Cold.Machine

namespace Cold
open OeisA380328
variable {u a b c d h : Nat}

theorem unit_of_clean (hu : 2 ≤ u) (ha : InCleanClosure u a) : Nat.Coprime a u := by
  induction ha with
  | one => simp [Nat.Coprime]
  | @of_dvd v t d _ _ dvd _ ih =>
    have co : Nat.Coprime (v+t*u) u := by rw [Nat.Coprime,Nat.gcd_add_mul_right_left];exact ih
    exact gcd_mod_eq_one (by omega) (Nat.Coprime.coprime_dvd_left dvd co)
  | of_mul _ _ _ _ h1 h2 => exact gcd_mod_eq_one (by omega) (h1.mul_left h2)

theorem sub_dvd (eq : a % u = b % u) : u ∣ a-b := by
  refine ⟨a/u-b/u,?_⟩
  rw [Nat.mul_sub]
  have := Nat.mod_add_div a u
  have := Nat.mod_add_div b u
  omega

theorem cancel_mod (co : Nat.Coprime d u) (eq : d*a % u = d*b % u) : a%u = b%u := by
  have get (x y : Nat) (e : d*x % u = d*y % u) (le : y ≤ x) : x%u=y%u := by
    have dvd := sub_dvd e
    rw [←Nat.mul_sub] at dvd
    have dv := co.symm.dvd_of_dvd_mul_left dvd
    obtain ⟨j,hj⟩ := dv
    rw [show x = y+u*j by omega,Nat.add_mul_mod_self_left]
  rcases Nat.le_total a b with t|t
  · exact (get b a eq.symm t).symm
  exact get a b eq t

theorem clean_scale (hu : 2 ≤ u) (hs : IsStabilizer u h) (ha : 1 ≤ a) (lt : a < u) :
    InCleanClosure u (h*a%u) ↔ InCleanClosure u a := by
  have ne := coprime_mul_mod_ne_zero (by omega) hs.2.2.1 ha lt
  constructor
  · intro t
    obtain ⟨j,sj,inv⟩ := isStabilizer_inv hu hs
    have l := Nat.mod_lt (h*a) (show 0 < u by omega)
    have eq : j*(h*a%u)%u = a := by
      rw [Nat.mul_mod_mod, ←Nat.mul_assoc, ←Nat.mod_mul_mod, inv,Nat.one_mul,Nat.mod_eq_of_lt lt]
    have clean := sj.2.2.2 _ t (by omega) l (by omega)
    rwa [eq] at clean
  exact fun t => hs.2.2.2 _ t ha lt ne

def orbit (hu : 3 ≤ u) (odd : u%2 = 1) (co : Nat.Coprime a u) : Orbit u where
  x i := 2^i*a%u
  b i := 2*(2^i*a%u) / u
  pos i := by
    have cp : Nat.Coprime 2 u := (isStabilizer_two hu odd).2.2.1
    have eq := gcd_mod_eq_one (by omega : 1 ≤ u) ((cp.pow_left i).mul_left co)
    apply Classical.byContradiction
    intro lt
    rw [show 2^i*a%u = 0 by omega, Nat.gcd_zero_left] at eq
    omega
  lt _ := Nat.mod_lt _ (by omega)
  unit i := by
    have cp : Nat.Coprime 2 u := (isStabilizer_two hu odd).2.2.1
    exact gcd_mod_eq_one (by omega) ((cp.pow_left i).mul_left co)
  bit i := by
    have := Nat.mod_lt (2^i*a) (show 0 < u by omega)
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < u)]
    omega
  step i := by
    have e : 2^(i+1)*a%u = 2*(2^i*a%u)%u := by
      rw [Nat.mul_mod_mod,Nat.pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc]
    rw [e,Nat.mul_comm _ u,Nat.mod_add_div]

def Lift (o : Orbit u) (q : Nat) := ∃ i c : Nat, c ≤ 3 ∧ q ∣ o.x i + c*u

def hasInv (q : Nat) := allLt q (fun r => decide (r=0) ||
    (List.range q).any (fun v => (v*r+1)%q == 0))

theorem avoid_of_no_lift (o : Orbit u) {q : Nat} (pos : 11 ≤ q) (co : Nat.Coprime q u)
    (inv : hasInv q = true) (no : ¬Lift o q) : Avoid q o.b := by
  have h := allLt_spec inv (u%q) (Nat.mod_lt _ (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at h
  have nz : u%q ≠ 0 := fun e => by have := co.eq_one_of_dvd (Nat.dvd_of_mod_eq_zero e);omega
  obtain ⟨v,_,eq⟩ := h.resolve_left nz
  have e : (v*u+1)%q = 0 := by
    have z := eq_of_beq eq
    rw [← Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_add_mod] at z
    exact z
  have dvd (x : Nat) : q ∣ x + (v*x%q)*u := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.add_mod_mod, Nat.mod_mul_mod, Nat.add_mod_mod]
    have g : x + v*x*u = x*(v*u+1) := by
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,Nat.mul_comm v x,Nat.mul_assoc]
    rw [g,Nat.mul_mod,e,Nat.mul_zero,Nat.zero_mod]
  refine ⟨fun i => v*o.x i%q,?_⟩
  intro i
  refine ⟨?_,Nat.mod_lt _ (by omega),?_⟩
  · apply Classical.byContradiction
    intro lt
    change ¬ 4 ≤ v*o.x i%q at lt
    exact no ⟨i,v*o.x i%q,by omega,dvd (o.x i)⟩
  dsimp only
  rw [← Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_add_mod,
      Nat.mul_left_comm 2 v,o.step,Nat.mul_add,Nat.add_assoc,
      Nat.mul_left_comm v (o.b i),← Nat.mul_succ]
  rw [Nat.add_mod _ (_*_),Nat.mul_mod (o.b i),e]
  simp

end Cold
