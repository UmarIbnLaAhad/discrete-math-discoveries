import Subsets.Model

namespace Subsets
open Finset

/- The digit array is only a candidate finite initial segment. Each row
   is checked against the coefficient recurrence in the kernel. -/
namespace Start
def sample (m : ℕ) : ℕ :=
  [0,1,2,3,1,2,5,6,10,11,11,15,17,19,23,23,27,33,36,42,46,49,56,
    61,66,72,78,86,96,106,114,123,132,143,157,170,184].getD m 0

def degree : ℕ → ℕ
  | 0 => 0
  | m+1 => degree m + sample (m+1)

def pack : ℕ → ℕ
  | 0 => 1
  | m+1 => pack m + (pack m <<< (40 * sample (m+1)))

def digit (m j : ℕ) := if j ≤ degree m then ((pack m >>> (40*j)) % 1099511627776) else 0

def through : ℕ → (ℕ → Bool) → Bool
  | 0,_ => true
  | m+1,f => f m && through m f

lemma get {n : ℕ} {f : ℕ → Bool} (h : through n f = true) (i : ℕ) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [through,Bool.and_eq_true] at h
    by_cases e : i = n
    · subst i;exact h.1
    exact ih h.2 (by omega)

def tick (m : ℕ) : Bool :=
  decide (sample (m+1) = if m+1 ≤ 3 then m+1 else digit m (m+1)) &&
  through (degree (m+1)+1) (fun j =>
    decide (digit (m+1) j = addWeight (digit m) (sample (m+1)) j))

def checks (j : ℕ) := decide (
  depth 2026 j ^ 3 ≤ 300 * digit 36 j ∧
  -40 ≤ gap (digit 36) j ∧
  (35 ≤ j → 0 ≤ gap (digit 36) j) ∧
  (100 ≤ depth 2027 j → 20*(depth 2027 j:ℤ) ≤ gap (digit 36) j + 40*36))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma ticks_ok : through 36 tick = true := by decide +kernel

set_option maxRecDepth 10000 in
lemma checks_ok : through 2028 checks = true := by decide +kernel

lemma agree (m : ℕ) (hm : m ≤ 36) :
    a m = sample m ∧ width m = degree m ∧ ∀ j, row m j = digit m j := by
  induction m with
  | zero =>
    refine ⟨rfl,by simp [width,degree],?_⟩
    intro j
    by_cases z : j = 0
    · subst j;rfl
    · simp only [row,z,ite_false,digit,degree,show ¬ j ≤ 0 by omega]
  | succ m ih =>
    obtain ⟨_,size,h⟩ := ih (by omega)
    have chk := get ticks_ok m hm
    rw [tick,Bool.and_eq_true,decide_eq_true_eq] at chk
    have w : a (m+1) = sample (m+1) := by
      rw [a,Nat.add_sub_cancel,h,chk.1]
    have eq : width (m+1) = degree (m+1) := by rw [width_succ,size,w,degree]
    refine ⟨w,eq,?_⟩
    intro j
    by_cases small : j ≤ degree (m+1)
    · rw [row_succ,w,funext h]
      have t := get chk.2 j (by omega)
      rw [decide_eq_true_eq] at t
      exact t.symm
    · rw [row_support (by omega),digit,ite_eq_right small]

lemma initial_gt (m : ℕ) (lo : 8 ≤ m) (hi : m ≤ 36) : m < a m := by
  have t : through 37 (fun i => decide (8 ≤ i → i < sample i)) = true := by decide +kernel
  rw [(agree m hi).1]
  exact of_decide_eq_true (get t m (by omega)) lo

end Start

lemma base_inv : Inv 36 := by
  obtain ⟨v,w,h⟩ := Start.agree 36 le_rfl
  have e : width 36 = 2026 := w
  have f : a 36 = 184 := v
  have chk (j : ℕ) (hj : j < 2028) := of_decide_eq_true (Start.get Start.checks_ok j hj)
  constructor
  · omega
  · omega
  · intro j
    rw [e,h]
    by_cases le : j < 2028
    · exact (chk _ le).1
    · have z : depth 2026 j = 0 := by unfold depth;omega
      simp [z]
  · intro j
    rw [e,funext h]
    by_cases le : j < 2028
    · exact (chk _ le).2
    · have z : depth 2027 j = 0 := by unfold depth;omega
      have g : gap (Start.digit 36) j = 0 := by
        rw [←funext h,gap,shift,ite_eq_left (by omega),
            row_support (show width 36 < j-1 by omega),row_support (show width 36 < j by omega)]
        simp
      rw [g,z];omega

end Subsets
