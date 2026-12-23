module

public import Quad.Ext

set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public noncomputable section

open Finset
namespace Quad.Ext.Boolean

variable {J : Type} {k : ℕ} {f g z w : E J F}

/-- Sum the values of a Boolean function on the subcube supported on S.
In characteristic two this gives its multilinear coefficient at S. -/
def coeff (f : E J F) (S : Finset J) : F := ∑ T ∈ S.powerset, f T

def top (k : ℕ) (f : E J F) : E J F :=
  fun S => if S.card = k then coeff f S else 0

/-- The degree is at most k and the degree k coefficient vector is z. -/
def Head (k : ℕ) (f z : E J F) : Prop :=
  ∀ S, (k ≤ S.card → coeff f S = z S) ∧ (S.card ≠ k → z S = 0)

theorem Head.eq_top (h : Head k f z) : top k f = z := by
  funext S
  by_cases he : S.card = k
  · rw [top,ite_eq_left he]
    exact (h S).1 he.ge
  · rw [top,ite_eq_right he,(h S).2 he]

theorem Head.canonical (h : Head k f z) : Head k f (top k f) := h.eq_top.symm ▸ h

theorem top_small (k : ℕ) (f : E J F) : small k (top k f) := by
  intro S hs
  exact ite_eq_right hs.ne'

private theorem head_zero (k : ℕ) : Head k (0 : E J F) 0 := by
  intro S
  simp [coeff]

private theorem Head.add (h : Head k f z) (h' : Head k g w) : Head k (f+g) (z+w) := by
  intro S
  constructor
  · intro hs
    simp only [coeff, Pi.add_apply, sum_add_distrib]
    exact congrArg₂ (· + ·) ((h S).1 hs) ((h' S).1 hs)
  · intro hs
    rw [Pi.add_apply,(h S).2 hs,(h' S).2 hs,add_zero]

private theorem Head.smul (h : Head k f z) (c : F) : Head k (c • f) (c • z) := by
  intro S
  constructor
  · intro hs
    simp only [coeff,Pi.smul_apply,smul_eq_mul,← mul_sum]
    exact congrArg (c * ·) ((h S).1 hs)
  · intro hs
    rw [Pi.smul_apply,(h S).2 hs,smul_zero]

private theorem head_sum {ι : Type} [Fintype ι] (g w : ι → E J F)
    (h : ∀ i, Head k (g i) (w i)) : Head k (∑ i, g i) (∑ i, w i) := by
  intro S
  constructor
  · intro hs
    simp only [coeff,Finset.sum_apply]
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => (h i S).1 hs)
  · intro hs
    rw [Finset.sum_apply]
    exact sum_eq_zero (fun i _ => (h i S).2 hs)

private theorem Head.raise (h : Head k f z) {l : ℕ} (hl : k < l) : Head l f 0 := by
  intro S
  refine ⟨fun hs => ?_,fun _ => rfl⟩
  exact ((h S).1 (hl.le.trans hs)).trans ((h S).2 (hl.trans_le hs).ne')

variable [LinearOrder J]

theorem head_one : Head 0 (1 : E J F) (top 0 1) := by
  intro S
  by_cases hs : S = ∅
  · subst S
    simp [top]
  rw [top,ite_eq_right (show S.card ≠ 0 by simpa using hs)]
  refine ⟨fun _ => ?_,fun _ => rfl⟩
  obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp hs
  rw [coeff,← insert_erase hi,sum_powerset_insert (notMem_erase i S)]
  exact twice _

def point (S : Finset J) (i : J) : F := if i ∈ S then 1 else 0

private def bit (i : J) (f : E J F) : E J F := fun S => point S i * f S

private theorem coeff_bit (i : J) (f : E J F) (S : Finset J) (hi : i ∈ S) :
    coeff (bit i f) S = coeff f S + coeff f (S.erase i) := by
  have h₀ : ∑ T ∈ (S.erase i).powerset, bit i f T = 0 := by
    apply sum_eq_zero
    intro T ht
    have h : i ∉ T := fun h => notMem_erase i S (mem_powerset.mp ht h)
    simp [bit,point,h]
  have h₁ (T : Finset J) : bit i f (insert i T) = f (insert i T) := by
    simp [bit,point]
  unfold coeff
  conv_lhs => rw [← insert_erase hi,sum_powerset_insert (notMem_erase i S)]
  conv_rhs => lhs; rw [← insert_erase hi,sum_powerset_insert (notMem_erase i S)]
  simp only [h₀,h₁,zero_add]
  rw [add_comm _ (∑ T ∈ (S.erase i).powerset, f T), ← add_assoc,twice,zero_add]

private theorem Head.timesBit (h : Head k f z) (i : J) : Head (k+1) (bit i f) (up i z) := by
  intro S
  by_cases hi : i ∈ S
  · have he := card_erase_add_one hi
    rw [up,ite_eq_left hi]
    constructor
    · intro hs
      rw [coeff_bit i f S hi,(h S).1 (by omega),(h S).2 (by omega),zero_add]
      exact (h _).1 (by omega)
    · intro hs
      exact (h _).2 (by omega)
  rw [up,ite_eq_right hi]
  refine ⟨fun _ => ?_,fun _ => rfl⟩
  apply sum_eq_zero
  intro T ht
  have ht' : i ∉ T := fun h => hi (mem_powerset.mp ht h)
  change point T i * f T = 0
  simp [point,ht']

variable [Fintype J]

private def quadratic (M : J → J → F) (x : J → F) : F :=
  ∑ i, ∑ j, if i < j then M i j * (x i * x j) else 0

private theorem polar_quadratic (M : J → J → F) (hd : ∀ i, M i i = 0)
    (hs : ∀ i j, M i j = M j i) (x y : J → F) :
    quadratic M (x+y) + quadratic M x + quadratic M y =
      ∑ i, ∑ j, x i * y j * M i j := by
  let a (i j : J) := if i < j then x i * y j * M i j else 0
  let b (i j : J) := if i < j then y i * x j * M i j else 0
  have h : quadratic M (x+y) + quadratic M x + quadratic M y =
      (∑ i, ∑ j, a i j) + (∑ i, ∑ j, b i j) := by
    simp only [quadratic,← sum_add_distrib]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    by_cases hij : i < j
    · simp only [a,b,hij,↓reduceIte,Pi.add_apply]
      calc
        _ = (M i j * (x i * x j) + M i j * (x i * x j)) +
            (M i j * (y i * y j) + M i j * (y i * y j)) +
            (x i * y j * M i j + y i * x j * M i j) := by ring
        _ = _ := by rw [twice,twice,zero_add,zero_add]
    · simp [a,b,hij]
  have hswap : (∑ i, ∑ j, b i j) = ∑ i, ∑ j, b j i := sum_comm
  rw [h,hswap,← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [a,b,hij,not_lt_of_ge hij.le]
  · subst j
    simp [a,b,hd]
  · simp only [a,b,hij,not_lt_of_ge hij.le,↓reduceIte,zero_add,hs j i]
    rw [mul_comm (y j)]

omit [Fintype J] in
private theorem point_insert (i : J) (T : Finset J) (hi : i ∉ T) :
    point (insert i T) = point {i} + point T := by
  funext j
  by_cases he : j = i
  · subst j
    simp [point,hi]
  · simp [point,he]

/-- Recover the constant and linear terms from evaluations and the
quadratic part from the polar identity. -/
private theorem indicator_formula (M : J → J → F) (hd : ∀ i, M i i = 0)
    (hs : ∀ i j, M i j = M j i) (P : (J → F) → F)
    (hp : ∀ x y, P (x+y) + P x + P y + P 0 = ∑ i, ∑ j, x i * y j * M i j) :
    ∃ (c : F) (l : J → F), ∀ S : Finset J,
      1 + P (point S) = c + (∑ i, l i * point S i) + quadratic M (point S) := by
  let g (x : J → F) := P x + P 0 + quadratic M x
  have hg (x y : J → F) : g (x+y) = g x + g y := by
    apply sub_eq_zero.mp
    have hneg (a : F) : -a = a := neg_eq_of_add_eq_zero_left (twice a)
    rw [sub_eq_add_neg,hneg]
    unfold g
    calc
      _ = (P (x+y) + P x + P y + P 0) +
        (quadratic M (x+y) + quadratic M x + quadratic M y) + (P 0 + P 0) := by ring
      _ = 0 := by rw [hp,polar_quadratic M hd hs,twice,twice,add_zero]
  have hlin (S : Finset J) : g (point S) = ∑ i ∈ S, g (point {i}) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [show point (∅ : Finset J) = 0 by funext j; simp [point],sum_empty]
      simp [g,quadratic,twice]
    | @insert i T hi ih =>
      rw [point_insert i T hi,hg,ih,sum_insert hi]
  refine ⟨1 + P 0,fun i => g (point {i}),fun S => ?_⟩
  have ht : (∑ i, g (point {i}) * point S i) = g (point S) := by
    rw [hlin S]
    simp [point,mul_ite]
  rw [ht]
  unfold g
  symm
  calc
    _ = 1 + P (point S) + (P 0 + P 0) + (quadratic M (point S) + quadratic M (point S)) := by ring
    _ = _ := by rw [twice,twice,add_zero,add_zero]

/-- Multiplying a function by the indicator of a quadratic zero
multiplies the highest possible homogeneous part by its exterior form. -/
theorem Head.quad (h : Head k f z)
    (M : J → J → F) (hd : ∀ i, M i i = 0) (hs : ∀ i j, M i j = M j i)
    (P : (J → F) → F)
    (hp : ∀ x y, P (x+y) + P x + P y + P 0 = ∑ i, ∑ j, x i * y j * M i j) :
    Head (k+2) (fun S => (1 + P (point S)) * f S) (step M z) := by
  obtain ⟨c,l,he⟩ := indicator_formula M hd hs P hp
  have hdec : (fun S => (1+P (point S)) * f S) =
      c • f + (∑ i, l i • bit i f) +
      (∑ i, ∑ j, if i < j then M i j • bit i (bit j f) else 0) := by
    funext S
    rw [he S]
    simp only [quadratic,bit,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      add_mul,sum_mul,ite_apply,Pi.zero_apply,ite_mul,zero_mul,mul_assoc]
  have hlin : Head (k+2) (∑ i, l i • bit i f) 0 := by
    simpa only [sum_const_zero] using
      (head_sum (k:=k+2) (fun i => l i • bit i f) (fun _ => 0)
        (fun i => ((h.timesBit i).smul (l i)).raise (by omega)))
  have hquad : Head (k+2) (∑ i, ∑ j, if i < j then M i j • bit i (bit j f) else 0)
      (step M z) := by
    unfold step
    refine head_sum _ _ (fun i => head_sum _ _ (fun j => ?_))
    by_cases hij : i < j
    · rw [ite_eq_left hij,ite_eq_left hij]
      exact ((h.timesBit j).timesBit i).smul _
    · rw [ite_eq_right hij,ite_eq_right hij]
      exact head_zero _
  rw [hdec]
  simpa only [zero_add] using
    ((((h.smul c).raise (show k < k+2 by omega)).add hlin).add hquad)


end Quad.Ext.Boolean
