import GraphTerms.Tangent

noncomputable section
open Finset
open scoped Classical
namespace GraphTerms

variable {n k q t : ℕ}

lemma adj_step (hk : 1 ≤ k) :
    adjCost (k+1) - adjCost k = 2^(k-1)*(k:ℤ)+1 := by
  unfold adjCost
  rw [Nat.add_sub_cancel, show (2:ℤ)^k = 2^(k-1)*2 by
    rw [← pow_succ,Nat.sub_add_cancel hk]]
  push_cast
  ring

lemma plane_step (n t : ℕ) (hk : 1 ≤ k) :
    plane n (k+1) t - plane n k t =
      2^(t-2)*(2*(k:ℤ)+2-t) - (2^(k-1)*(k:ℤ)+1) := by
  rw [←adj_step hk]
  unfold plane
  push_cast
  ring

lemma plane_next (n k : ℕ) (ht : 2 ≤ t) :
    plane n k (t+1) - plane n k t =
      2^(t-2)*((n:ℤ) + k*((k:ℤ)-t-1)) := by
  unfold plane
  rw [show t+1-2=t-2+1 by omega,pow_succ]
  push_cast
  ring

lemma falling (lo : 1 ≤ k) (before : k < n.sqrt) :
    price n (k+1) < price n k := by
  let t := k+1+n/(k+1)
  have e : k+1 ≤ n/(k+1) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < k+1)).mpr (Nat.le_sqrt.mp before)
  have ht : 2*(k:ℤ)+2-(t:ℤ) ≤ 0 := by unfold t;omega
  have kn := Nat.sqrt_le_self n
  change plane n (k+1) t < _
  refine lt_of_lt_of_le ?_ (plane_price lo (by omega) (show 2 ≤ t by omega))
  have h := plane_step n t lo
  have h1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (2:ℤ)^(t-2) by positivity) ht
  have h2 : (0:ℤ) ≤ 2^(k-1)*(k:ℤ) := by positivity
  omega

lemma active_plane (lo : 1 ≤ k) (kn : k ≤ n) (after : n.sqrt ≤ k) :
    ∃ q, 1 ≤ q ∧ q ≤ k+1 ∧ price n k = plane n k (k+q) := by
  have low : 1 ≤ n/k := (Nat.le_div_iff_mul_le lo).mpr (by simpa)
  by_cases b : n/k ≤ k+1
  · exact ⟨n/k,low,b,rfl⟩
  have e : k+2 ≤ n/k := by omega
  have u := (Nat.le_div_iff_mul_le lo).mp e
  have v : n < (k+1)*(k+1) := Nat.sqrt_lt.mp (by omega)
  have h : n = (k+2)*k := by nlinarith
  have qeq : n/k = k+2 := by rw [h,Nat.mul_div_cancel _ lo]
  refine ⟨k+1,by omega,le_rfl,?_⟩
  unfold price
  rw [qeq,show k+(k+2)=k+(k+1)+1 by omega]
  have p := plane_next n k (show 2 ≤ k+(k+1) by omega)
  have z : (n:ℤ)+k*((k:ℤ)-((k+(k+1):ℕ):ℤ)-1)=0 := by
    rw [h];push_cast;ring
  rw [z,mul_zero] at p
  exact sub_eq_zero.mp p

lemma rising (lo : 2 ≤ k) (kn : k < n) (after : n.sqrt ≤ k) :
    price n k < price n (k+1) := by
  obtain ⟨q,qp,qu,e⟩ := active_plane (by omega : 1 ≤ k) kn.le after
  rw [e]
  refine lt_of_lt_of_le ?_ (plane_price (k := k+1) (by omega) kn (show 2 ≤ k+q by omega))
  have p : (k:ℤ)+1 ≤ 2^(q-1)*((k:ℤ)+2-q) := by
    have t : (q:ℤ) ≤ 2^(q-1) := by
      have h : q ≤ 2^(q-1) := by have := Nat.lt_two_pow_self (n := q-1); omega
      exact_mod_cast h
    have a : 0 ≤ (q:ℤ)-1 := by omega
    have b : 0 ≤ (k:ℤ)+1-q := by omega
    have f := mul_nonneg a b
    have j := mul_le_mul_of_nonneg_right t (show 0 ≤ (k:ℤ)+2-q by omega)
    linarith only [f,j]
  have h := plane_step n (k+q) (show 1 ≤ k by omega)
  rw [show k+q-2=(k-1)+(q-1) by omega,pow_add] at h
  push_cast at h
  have l : (2:ℤ) ≤ 2^(k-1) := by
    have t : 2^1 ≤ 2^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast t
  have u := mul_le_mul_of_nonneg_left p (show 0 ≤ (2:ℤ)^(k-1) by positivity)
  linarith only [h,u,l]

lemma strict_left (lo : 1 ≤ k) (h : k < n.sqrt) : optimum n < price n k := by
  suffices s : ∀ d, ∀ j : ℕ, 1 ≤ j → n.sqrt = j+d → d > 0 → price n n.sqrt < price n j by
    exact s (n.sqrt-k) k lo (by omega) (by omega)
  intro d
  induction d with
  | zero => intros;omega
  | succ d ih =>
    intro j hj e _
    have a := falling hj (show j < n.sqrt by omega)
    by_cases z : d = 0
    · rwa [show n.sqrt = j+1 by omega]
    exact (ih (j+1) (by omega) (by omega) (by omega)).trans a

lemma strict_right (hn : 4 ≤ n) (kn : k ≤ n) (h : n.sqrt < k) : optimum n < price n k := by
  have p : 2 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  induction k with
  | zero => omega
  | succ k ih =>
    have step := rising (show 2 ≤ k by omega) (by omega : k < n) (by omega)
    by_cases a : n.sqrt = k
    · unfold optimum
      rwa [a]
    exact (ih (by omega) (by omega)).trans step

lemma optimum_le (lo : 1 ≤ k) (kn : k ≤ n) : optimum n ≤ price n k := by
  rcases lt_trichotomy k n.sqrt with a|a|a
  · exact (strict_left lo a).le
  · rw [a];exact le_rfl
  by_cases h : 4 ≤ n
  · exact (strict_right h kn a).le
  have check : ∀ i j : Fin 4, 1 ≤ j.val → j.val ≤ i.val →
      optimum i.val ≤ price i.val j.val := by decide +kernel
  exact check ⟨n,by omega⟩ ⟨k,by omega⟩ lo kn

lemma unique_k (hn : 4 ≤ n) (lo : 1 ≤ k) (kn : k ≤ n) (h : price n k ≤ optimum n) :
    k = n.sqrt := by
  rcases lt_trichotomy k n.sqrt with a|a|a
  · exact (strict_left lo a).not_ge h |>.elim
  · exact a
  · exact (strict_right hn kn a).not_ge h |>.elim

lemma Fits.opt {b : ℕ} (h : Fits n b) : optimum n ≤ (b:ℤ) := by
  obtain ⟨C,l,p,e,le,_⟩ := h
  exact ((optimum_le (card_pos.mpr p) (by omega)).trans (price_le p e)).trans
    (by exact_mod_cast le)

def closedForm (n : ℕ) : ℤ :=
  let s := n.sqrt
  ((s:ℤ) + (n%s:ℕ))*2^(s+n/s-2) - ((s:ℤ)-2)*2^(s-1) - s - 1

lemma closedForm_eq (n : ℕ) : closedForm n = optimum n - 1 := by
  have e : (n:ℤ) = (n.sqrt:ℤ)*((n/n.sqrt:ℕ):ℤ) + (n%n.sqrt:ℕ) := by
    exact_mod_cast (Nat.div_add_mod n n.sqrt).symm
  unfold closedForm optimum price plane adjCost
  simp only [Nat.cast_add]
  rw [e]
  ring

end GraphTerms
