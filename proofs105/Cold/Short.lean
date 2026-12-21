import Cold.Arithmetic

/-! Small moduli, via the least missing unit and two sorts of short witnesses. -/
namespace Cold
open OeisA380328

def factorOf (r d : Nat) := 1 < d ∧ d < r ∧ r % d = 0
instance (r d : Nat) : Decidable (factorOf r d) := by unfold factorOf;infer_instance

theorem no_factor {r d : Nat} (h : IsPrime r) (e : factorOf r d) : False := by
  obtain ⟨lo,hi,div⟩ := e
  have := h.2 d (Nat.dvd_of_mod_eq_zero div)
  omega

structure PrimeSlots where
  n : Nat
  lookup : Nat → Nat
  entries : Nat → Nat

def PrimeSlots.valid (s : PrimeSlots) : Bool :=
  allLt 22051 (fun r =>
    let j := s.lookup r
    decide (r ≤ 1 ∨ factorOf r j ∨ (256 ≤ j ∧ j-256 < s.n ∧ s.entries (j-256) = r)))

theorem PrimeSlots.get {s : PrimeSlots} (ok : s.valid = true) {r : Nat}
    (prime : IsPrime r) (size : r ≤ 22050) : ∃ j, j < s.n ∧ s.entries j = r := by
  have h := allLt_spec ok r (by omega)
  rw [decide_eq_true_eq] at h
  have := prime.1
  rcases h with h | h | ⟨_,le,eq⟩
  · omega
  · exact (no_factor prime h).elim
  · exact ⟨_,le,eq⟩

def short (u r w : Nat) : Bool :=
  let a := w%32768
  let b := w/32768%32768
  let c := w/1073741824
  if a=0 then decide (b ≤ 64 ∧ 2^b*r%u < r)
  else decide (1 ≤ a ∧ a < r ∧ 1 ≤ b ∧ b < r ∧
     Nat.gcd a u = 1 ∧ Nat.gcd b u = 1 ∧ a*b ≤ 4*u ∧
     c ≤ 3 ∧ (a*b%u+c*u)%r = 0)

def rowValid (s : PrimeSlots) (p w : Nat) :=
  let u := 105*p
  allLt s.n fun j =>
    let r := s.entries j
    decide (u < 2*r ∨ Nat.gcd r u ≠ 1) || short u r (field 32 w j)

variable {r u w : Nat}

theorem shorter_pow (hu : 3 ≤ u) (odd : u%2=1)
    (pr : 1 ≤ r) (ru : r < u) (co : Nat.gcd r u = 1)
    (sm : ∀ a, 1 ≤ a → a < r → Nat.gcd a u = 1 → InCleanClosure u a)
    (b : Nat) (le : 2^b*r%u < r) : InCleanClosure u r := by
  have h := isStabilizer_pow (by omega) (isStabilizer_two hu odd) b
  have pn := coprime_mul_mod_ne_zero (by omega) h.2.2.1 pr ru
  have cp := gcd_mod_eq_one (by omega : 1 ≤ u) (gcd_mul_eq_one (by omega) h.2.2.1 co)
  apply (clean_scale (by omega) h pr ru).mp
  rw [Nat.mod_mul_mod] at pn cp ⊢
  exact sm _ (by omega) le cp

theorem short_enough (hu : 3 ≤ u) (odd : u%2=1)
    (pr : 1 ≤ r) (ru : r < u) (co : Nat.gcd r u = 1)
    (sm : ∀ a, 1 ≤ a → a < r → Nat.gcd a u = 1 → InCleanClosure u a)
    (ok : short u r w = true) : InCleanClosure u r := by
  let a := w%32768
  let b := w/32768%32768
  let c := w/1073741824
  dsimp only [short] at ok
  split at ok
  · rw [decide_eq_true_eq] at ok
    exact shorter_pow hu odd pr ru co sm b ok.2
  · rw [decide_eq_true_eq] at ok
    obtain ⟨pa,ar,pb,br,ca,cb,le,hc,dv⟩ := ok
    have h1 := sm a pa ar ca
    have h2 := sm b pb br cb
    have hp := InCleanClosure.of_mul h1 h2 le (coprime_mul_mod_ne_zero
      (by omega) ca pb (Nat.lt_trans br ru))
    have x := InCleanClosure.of_dvd hp hc (Nat.dvd_of_mod_eq_zero dv)
      (by rw [Nat.mod_eq_of_lt ru];omega)
    rwa [Nat.mod_eq_of_lt ru] at x

theorem short_full {s : PrimeSlots} {p : Nat} (check : s.valid = true)
    (prime : IsPrime p) (lo : 7 < p) (hi : p ≤ 420) (v : rowValid s p w = true) :
    ∀ r, 1 ≤ r → r < 105*p → Nat.gcd r (105*p) = 1 → InCleanClosure (105*p) r := by
  let u := 105*p
  have hu : 3 ≤ u := by unfold u;omega
  have half : u ≤ 44100 := by unfold u;omega
  have odd : u%2 = 1 := by
    have op : p%2 = 1 := by
      have ne : p%2 ≠ 0 := fun h => by
        have := prime.2 2 (Nat.dvd_of_mod_eq_zero h)
        omega
      omega
    unfold u;omega
  change ∀ r, 1 ≤ r → r < u → Nat.gcd r u = 1 → InCleanClosure u r
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro pr ru co
    have sm := fun a pa ar => ih a ar pa (Nat.lt_trans ar ru)
    by_cases x : 2*r ≤ u
    · apply Classical.byContradiction
      intro bad
      have rp := inCleanClosure_least_missing_is_prime hu pr ru co bad sm
      obtain ⟨i,il,e⟩ := PrimeSlots.get check rp (by omega)
      have b := allLt_spec v _ il
      rw [Bool.or_eq_true,decide_eq_true_eq,e] at b
      have good : ¬ (u < 2*r ∨ Nat.gcd r u ≠ 1) := by omega
      exact bad (short_enough hu odd pr ru co sm (b.resolve_left good))
    · apply shorter_pow hu odd pr ru co sm 1
      rw [Nat.pow_one,Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

end Cold
