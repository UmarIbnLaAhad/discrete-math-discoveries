import OeisA380328.CleanClosure

/-! Dynamics used in the initial stabilizer step for MO 516491. -/
namespace Cold
open OeisA380328

def allLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && allLt n f

theorem allLt_spec {f : Nat → Bool} {n : Nat} (h : allLt n f = true)
    (i : Nat) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allLt,Bool.and_eq_true] at h
    by_cases e : i = n
    · subst i;exact h.1
    exact ih h.2 (by omega)

/-- Read one fixed-width field of an integer. The proof checks the values,
so there is no reliance on how they were found or encoded. -/
def field (width data i : Nat) := (data >>> (width*i)) % 2^width

theorem eventually_flat (f : Nat → Nat) (start : Nat)
    (h : ∀ i, start ≤ i → f (i+1) ≤ f i) :
    ∃ j, start ≤ j ∧ ∀ i, j ≤ i → f (i+1) = f i := by
  suffices aux : ∀ v a, start ≤ a → f a = v →
      ∃ j, start ≤ j ∧ ∀ i, j ≤ i → f (i+1) = f i from aux _ start (by omega) rfl
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro a ha hv
    by_cases flat : ∀ i, a ≤ i → f (i+1) = f i
    · exact ⟨a,ha,flat⟩
    obtain ⟨i,hi⟩ := Classical.not_forall.mp flat
    have ai : a ≤ i := by omega
    have dec := h i (by omega)
    have le : f i ≤ f a := by
      clear hi dec
      induction i with
      | zero => have : a = 0 := by omega
                rw [this];exact Nat.le_refl _
      | succ i reci =>
        by_cases e : a = i+1
        · rw [e];exact Nat.le_refl _
        exact Nat.le_trans (h i (by omega)) (reci (by omega))
    exact ih (f (i+1)) (by omega) (i+1) (by omega) rfl

structure Orbit (u : Nat) where
  x : Nat → Nat
  b : Nat → Nat
  pos : ∀ i, 1 ≤ x i
  lt : ∀ i, x i < u
  unit : ∀ i, Nat.gcd (x i) u = 1
  bit : ∀ i, b i < 2
  step : ∀ i, 2*x i = x (i+1) + b i*u

def labelOK (v : Nat) : Bool :=
  let d := v/128
  let c := v%128
  decide (1 ≤ d ∧ d ≤ 64 ∧ c ≤ d)

def linked (v w bit : Nat) : Bool :=
  labelOK v && labelOK w &&
    decide (w/128 = v/128 ∧ 2*(v%128) = bit*(v/128) + w%128)

/-- An orbit cannot track rational binary digits with denominator at most 64
forever, since it is reduced and has a larger denominator. -/
theorem no_small_den {u : Nat} (hu : 64 < u) (o : Orbit u) (z : Nat → Nat) (a : Nat)
    (h : ∀ i, a ≤ i → linked (z i) (z (i+1)) (o.b i) = true) : False := by
  let d := fun i => z i / 128
  let c := fun i => z i % 128
  let E := fun i => (d i*o.x i - c i*u) + (c i*u - d i*o.x i)
  have spec (i : Nat) (ai : a ≤ i) :
      (1 ≤ d i ∧ d i ≤ 64 ∧ c i ≤ d i) ∧
      d (i+1) = d i ∧ 2*c i = o.b i*d i+c (i+1) := by
    have s := h i ai
    simp only [linked,labelOK,Bool.and_eq_true,decide_eq_true_eq] at s
    exact ⟨s.1.1,s.2⟩
  have bound (i) (ai : a ≤ i) : 0 < E i ∧ E i ≤ 64*u := by
    obtain ⟨⟨pd,du,cd⟩,_⟩ := spec i ai
    have le := Nat.mul_le_mul du (Nat.le_of_lt (o.lt i))
    have cl := Nat.mul_le_mul_right u (Nat.le_trans cd du)
    have neq : d i * o.x i ≠ c i*u := by
      intro eq
      have dvd : u ∣ o.x i * d i := by rw [Nat.mul_comm,eq]; exact Nat.dvd_mul_left _ _
      have co : Nat.Coprime u (o.x i) := by unfold Nat.Coprime; rw [Nat.gcd_comm,o.unit]
      have := Nat.le_of_dvd pd (co.dvd_of_dvd_mul_left dvd)
      omega
    unfold E
    omega
  have grow (i) (ai : a ≤ i) : E (i+1) = 2 * E i := by
    obtain ⟨_,de,ce⟩ := spec i ai
    have r := congrArg (fun k => d i*k) (o.step i)
    have s := congrArg (fun k => k*u) ce
    rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_left_comm (d i) (o.b i),
      ←Nat.mul_assoc (o.b i)] at r
    rw [Nat.mul_assoc 2, Nat.add_mul] at s
    unfold E
    rw [de]
    omega
  have growN (k : Nat) : k < E (a+k) := by
    induction k with
    | zero => rw [Nat.add_zero]; exact (bound a (by omega)).1
    | succ k ih =>
      rw [← Nat.add_assoc,grow _ (by omega)]
      omega
  exact (Nat.not_lt.mpr (bound (a+64*u) (by omega)).2) (growN (64*u))

end Cold
