import OeisA380328.Basic

/-! Translating the divisibility property to the maximal-divisor statement.
Density means that no positive threshold below q has a gap of ratio > 2. -/
namespace Cold
open OeisA380328

def SquareFree (q : Nat) : Prop := ∀ p, IsPrime p → ¬ p*p ∣ q

def Dense (q : Nat) : Prop :=
  1 ≤ q ∧ ∀ j, 1 ≤ j → j < q → ∃ e, e ∣ q ∧ j < e ∧ e ≤ 2*j

def InList (q : Nat) : Prop := SquareFree q ∧ Dense q

def MaximalDivisor (n q : Nat) : Prop :=
  q ∣ 4*n-2 ∧ InList q ∧ ∀ t, t ∣ 4*n-2 → InList t → t ∣ q

variable {n q t a p : Nat}

theorem coprime_prime (hp : IsPrime p) (no : ¬ p ∣ a) : Nat.Coprime p a := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h|h
  · exact h
  · have d := Nat.gcd_dvd_right p a
    rw [h] at d
    exact (no d).elim

theorem square_sub (h : SquareFree q) (d : t ∣ q) : SquareFree t :=
  fun _ rp le => h _ rp (Nat.dvd_trans le d)

theorem square_dvd (ht : 1 ≤ t) (free : SquareFree t)
    (each : ∀ p, IsPrime p → p ∣ t → p ∣ q) : t ∣ q := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases one : t = 1
    · rw [one];exact Nat.one_dvd _
    obtain ⟨p,hp,pt⟩ := exists_prime_dvd (show 2 ≤ t by omega)
    obtain ⟨r,eq⟩ := pt
    have pd : p ∣ t := ⟨r,eq⟩
    have rd : r ∣ t := ⟨p,eq.trans (Nat.mul_comm _ _)⟩
    have pr := Nat.pos_of_dvd_of_pos rd ht
    have lt : r < t := by
      rw [eq]
      have h := Nat.mul_lt_mul_of_pos_right (show 1 < p from hp.1) pr
      rwa [Nat.one_mul] at h
    have pq := each _ hp pd
    have rq := ih r lt pr (square_sub free rd) (fun j h d => each _ h (Nat.dvd_trans d rd))
    have co : Nat.Coprime p r := coprime_prime hp fun d =>
      free _ hp (by rw [eq]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) d)
    rw [eq]
    exact co.mul_dvd_of_dvd_of_dvd pq rq

theorem dense_mul (h : Dense a) (pos : 1 ≤ p) (bound : p ≤ 2*a) : Dense (a*p) := by
  refine ⟨Nat.mul_le_mul h.1 pos,?_⟩
  intro j hj lt
  by_cases small : j < a
  · obtain ⟨e,d,x,y⟩ := h.2 j hj small
    exact ⟨e,Nat.dvd_trans d (Nat.dvd_mul_right a p),x,y⟩
  by_cases middle : j < p
  · exact ⟨p,Nat.dvd_mul_left _ _,middle,by omega⟩
  have lo : 1 ≤ j/p := (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.one_mul];omega)
  have up : j/p < a := (Nat.div_lt_iff_lt_mul pos).mpr lt
  obtain ⟨b,d,x,y⟩ := h.2 _ lo up
  refine ⟨b*p,Nat.mul_dvd_mul d (Nat.dvd_refl _),(Nat.div_lt_iff_lt_mul pos).mp x,?_⟩
  have z := Nat.mul_le_mul_right p y
  rw [Nat.mul_assoc] at z
  exact Nat.le_trans z (Nat.mul_le_mul_left _ (Nat.div_mul_le_self j p))

theorem dense_from_steps (ht : 1 ≤ t)
    (step : ∀ d, d ∣ t → d < t → ∃ p, IsPrime p ∧ p ∣ t ∧ ¬ p ∣ d ∧ p ≤ 4*d) :
    Dense (2*t) := by
  suffices lift : ∀ k d, d ∣ t → 1 ≤ d → t-d ≤ k → Dense (2*d) → Dense (2*t) by
    apply lift t 1 (Nat.one_dvd _) (by decide) (by omega)
    exact ⟨by decide,fun j _ _ => ⟨2,by decide,by omega,by omega⟩⟩
  intro k
  induction k with
  | zero =>
    intro d dt _ le good
    have := Nat.le_of_dvd ht dt
    rw [show t=d by omega]
    exact good
  | succ k ih =>
    intro d dt hd le good
    have := Nat.le_of_dvd ht dt
    by_cases eq : d = t
    · rwa [eq] at good
    obtain ⟨p,hp,pt,no,b⟩ := step d dt (by omega)
    have more := (coprime_prime hp no).symm.mul_dvd_of_dvd_of_dvd dt pt
    have lt := Nat.mul_lt_mul_of_pos_left (show 1 < p from hp.1) hd
    rw [Nat.mul_one] at lt
    apply ih (d*p) more (by omega) (by omega)
    rw [←Nat.mul_assoc]
    exact dense_mul good (by have := hp.1;omega) (by omega)

theorem to_maximal {n q : Nat} (hn : 1 ≤ n) (h3 : 3 ∣ 2*n-1) (b : IsB n q)
    (dp : ∀ p, IsPrime p → p ∣ 2*n-1 → p ≤ 2*q → p ∣ q) : MaximalDivisor n q := by
  obtain ⟨even,sq,pr,st⟩ := isB_properties_of_divisibility n q hn h3 b dp
  have hq := b.1.1
  have two : 2 ∣ q := Nat.dvd_of_mod_eq_zero even
  have prod : 4*n-2 = 2*(2*n-1) := by omega
  have divides : q ∣ 4*n-2 := by
    rw [prod]
    refine square_dvd hq sq ?_
    intro p hp pd
    rcases pr p hp pd with e|d
    · rw [e];exact Nat.dvd_mul_right _ _
    exact Nat.dvd_trans d (Nat.dvd_mul_left _ _)
  have den := dense_from_steps (show 1 ≤ q/2 by omega) st
  rw [Nat.mul_div_cancel' two] at den
  refine ⟨divides,⟨sq,den⟩,?_⟩
  intro t td list
  let v := Nat.gcd t q
  have vt : v ∣ t := Nat.gcd_dvd_left t q
  have vq : v ∣ q := Nat.gcd_dvd_right t q
  have v1 := Nat.pos_of_dvd_of_pos vq hq
  have v2 := Nat.le_of_dvd hq vq
  have v3 := Nat.le_of_dvd list.2.1 vt
  by_cases eq : v = t
  · rwa [eq] at vq
  obtain ⟨w,wt,l,r⟩ := list.2.2 v v1 (by omega)
  have wq : w ∣ q := by
    refine square_dvd (by omega) (square_sub list.1 wt) ?_
    intro p hp pw
    have d := Nat.dvd_trans pw (Nat.dvd_trans wt td)
    rw [prod] at d
    rcases prime_dvd_mul hp d with h|h
    · exact Nat.dvd_trans h two
    have := Nat.le_of_dvd (show 0 < w by omega) pw
    exact dp p hp h (by omega)
  have := Nat.le_of_dvd v1 (show w ∣ v from Nat.dvd_gcd wt wq)
  omega

end Cold
