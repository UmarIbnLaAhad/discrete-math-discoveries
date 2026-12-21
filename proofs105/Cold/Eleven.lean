import Cold.Arithmetic
import Cold.First

namespace Cold
open OeisA380328

variable {u a q : Nat}

theorem catch_both (hu : 64 < u) (odd : u%2 = 1) (ha : InCleanClosure u a)
    (pa : 1 ≤ a) (au : a < u) (sa : InCleanClosure u 11) (co : Nat.Coprime 11 u)
    (cq : Nat.Coprime q u) (hi : 11 ≤ q) (qu : q < u)
    (x : Orbit u) (y : Orbit u)
    (hx : ∀ i, x.x i = 2^i*a%u) (hy : ∀ i, y.x i = 2^i*(11*a)%u)
    (ex : Lift x q) (ey : Lift y q) : InCleanClosure u (11*a%u) := by
  obtain ⟨i,c,hc,b,r⟩ := ex
  obtain ⟨j,d,hd,f,s⟩ := ey
  have xu := x.lt i
  have yu := y.lt j
  have xp := x.pos i
  have yp := y.pos j
  have pr : 1 ≤ b ∧ 11*b ≤ 4*u := by
    have h := Nat.mul_le_mul_right b hi
    have h' := Nat.mul_le_mul_right u hc
    have hpos : b ≠ 0 := fun e => by rw [e,Nat.mul_zero] at r; omega
    omega
  have ps : 1 ≤ f ∧ q*f ≤ 4*u ∧ f < u := by
    have h := Nat.mul_le_mul_right f hi
    have h' := Nat.mul_le_mul_right u hd
    have hpos : f ≠ 0 := fun e => by rw [e,Nat.mul_zero] at s; omega
    omega
  have bu : b < u := by omega
  have xi : InCleanClosure u (x.x i) := by
    rw [hx]
    exact (inCleanClosure_pow_two_mul (by omega) odd ha pa au i).1
  have cg : InCleanClosure u q := by
    have t := InCleanClosure.of_dvd xi hc (show q ∣ x.x i + c*u from ⟨b,r⟩)
      (by rw [Nat.mod_eq_of_lt qu];omega)
    rwa [Nat.mod_eq_of_lt qu] at t
  have cb : InCleanClosure u b := by
    have t := InCleanClosure.of_dvd xi hc (show b ∣ x.x i + c*u from ⟨q,r.trans (Nat.mul_comm _ _)⟩)
      (by rw [Nat.mod_eq_of_lt bu];omega)
    rwa [Nat.mod_eq_of_lt bu] at t
  have sb : InCleanClosure u (11*b%u) := InCleanClosure.of_mul sa cb pr.2
    (coprime_mul_mod_ne_zero (by omega) co pr.1 bu)
  have pb := Nat.mod_lt (11*b) (show 0 < u by omega)
  have nz := coprime_mul_mod_ne_zero (by omega) co pr.1 bu
  have xx := (inCleanClosure_pow_two_mul (by omega) odd sb (by omega) pb j).1
  have rx : q*b%u = 2^i*a%u := by
    rw [← r,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt xu,hx]
  have sy : q*f%u = 2^j*(11*a)%u := by
    rw [← s,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt yu,hy]
  have eq : 2^j*(11*b%u)%u = 2^i*f%u := by
    rw [Nat.mul_mod_mod]
    apply cancel_mod cq
    rw [show q*(2^j*(11*b)) = 2^j*(11*(q*b)) by ac_rfl,
      show q*(2^i*f)=2^i*(q*f) by ac_rfl,←Nat.mul_mod_mod (2^i),sy,Nat.mul_mod_mod]
    rw [←Nat.mul_assoc, ← Nat.mul_mod_mod, rx, Nat.mul_mod_mod]
    congr 1
    ac_rfl
  rw [eq] at xx
  have pow := isStabilizer_pow (by omega) (isStabilizer_two (by omega : 3 ≤ u) odd)
  have cf : InCleanClosure u f :=
    (clean_scale (by omega) (pow i) ps.1 ps.2.2).mp (by rw [Nat.mod_mul_mod];exact xx)
  have e : InCleanClosure u (q*f%u) := InCleanClosure.of_mul cg cf ps.2.1
    (coprime_mul_mod_ne_zero (by omega) cq ps.1 ps.2.2)
  rw [sy] at e
  have n := coprime_mul_mod_ne_zero (by omega) co pa au
  exact (clean_scale (by omega) (pow j) (show 1 ≤ 11*a%u by omega)
    (Nat.mod_lt _ (by omega))).mp (by rw [Nat.mod_mul_mod,Nat.mul_mod_mod];exact e)

theorem first_run (hu : 64 < u) (x y : Orbit u)
    (eq : ∀ i, 11*x.x i%u = y.x i) (high : ∀ i, 4*u < 11*x.x i) :
    run initial x.b y.b := by
  let r := fun i => 11*x.x i / u
  have id (i) : y.x i + u*r i = 11*x.x i := by
    rw [←eq];exact Nat.mod_add_div _ _
  have rg (i) : 4 ≤ r i ∧ r i < 11 := by
    constructor
    · apply Classical.byContradiction
      intro bad
      have le := Nat.mul_le_mul_left u (show r i ≤ 3 by omega)
      have := id i
      have := y.lt i
      have := high i
      omega
    · exact (Nat.div_lt_iff_lt_mul (by omega : 0 < u)).mpr
        (Nat.mul_lt_mul_of_pos_left (x.lt i) (by decide))
  refine ⟨fun i => r i-4,0,?_⟩
  intro i _
  have s : 2*r i+y.b i = r (i+1)+11*x.b i := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < u by omega)
    rw [Nat.mul_add,Nat.mul_left_comm u 2,Nat.mul_comm u (y.b i),
        Nat.mul_add u (r (i+1)), Nat.mul_left_comm u 11,Nat.mul_comm u (x.b i)]
    have := id i
    have := id (i+1)
    have := x.step i
    have := y.step i
    omega
  obtain ⟨lo,up⟩ := rg i
  obtain ⟨lo',up'⟩ := rg (i+1)
  refine ⟨show r i-4 < 7 by omega,y.bit i,x.bit i,?_⟩
  simp only [initial]
  rw [ite_eq_right (by omega)]
  omega

theorem stabilize_eleven (hu : 64 < u) (odd : u%2=1) (sa : InCleanClosure u 11)
    (co : Nat.Coprime 11 u)
    (q13 : Nat.Coprime 13 u) (q17 : Nat.Coprime 17 u) (q19 : Nat.Coprime 19 u)
    (q23 : Nat.Coprime 23 u) : IsStabilizer u 11 := by
  refine ⟨by omega,by omega,co,?_⟩
  intro a ha pa au _
  apply Classical.byContradiction
  intro no
  let x := orbit (by omega) odd (unit_of_clean (by omega) ha)
  let y := orbit (by omega) odd (co.mul_left (unit_of_clean (by omega) ha))
  have eq (i) : 11*x.x i%u = y.x i := by
    change 11*(2^i*a%u)%u = 2^i*(11*a)%u
    rw [Nat.mul_mod_mod,Nat.mul_left_comm]
  have high (i) : 4*u < 11*x.x i := by
    apply Classical.byContradiction
    intro b
    have t := (inCleanClosure_pow_two_mul (by omega) odd ha pa au i).1
    have prod := InCleanClosure.of_mul sa (show InCleanClosure u (x.x i) from t)
      (Nat.le_of_not_gt b) (coprime_mul_mod_ne_zero (by omega) co (x.pos i) (x.lt i))
    rw [eq] at prod
    have pj := isStabilizer_pow (by omega) (isStabilizer_two (by omega : 3 ≤ u) odd) i
    have nz := coprime_mul_mod_ne_zero (by omega) co pa au
    exact no ((clean_scale (by omega) pj (by omega) (Nat.mod_lt _ (by omega))).mp
      (by rw [Nat.mod_mul_mod,Nat.mul_mod_mod];exact prod))
  have miss (q : Nat) (hq : 11 ≤ q) (qu : q < u) (hc : Nat.Coprime q u)
      (inv : hasInv q = true) : Avoid q x.b ∨ Avoid q y.b := by
    by_cases hx : Lift x q
    · exact Or.inr (avoid_of_no_lift y hq hc inv fun hy =>
        no (catch_both hu odd ha pa au sa co hc hq qu x y (fun _ => rfl) (fun _ => rfl) hx hy))
    · exact Or.inl (avoid_of_no_lift x hq hc inv hx)
  exact impossible hu x y.b (first_run hu x y eq high)
    (miss 13 (by decide) (by omega) q13 (by decide))
    (miss 17 (by decide) (by omega) q17 (by decide))
    (miss 19 (by decide) (by omega) q19 (by decide))
    (miss 23 (by decide) (by omega) q23 (by decide))

end Cold
