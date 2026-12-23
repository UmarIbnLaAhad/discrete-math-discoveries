module
public import Dense50.Periods
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Finset.Density

/-! A common period of variation less than one belongs to the doubled support.
Specialization to uniform laws gives the set-theoretic theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open scoped Pointwise

variable {A : Finset G}

def unifOn (u : A.Nonempty) : Point G :=
  let : Nonempty A := u.to_subtype
  (uni A).image Subtype.val

omit [AddCommGroup G] [Module (ZMod 2) G] in
lemma ent_on (u : A.Nonempty) : (unifOn u).ent = log A.card := by
  let : Nonempty A := u.to_subtype
  have e : (unifOn u).ent = (uni A).ent :=
    H_push_inj (fun x : A => (x:G)) Subtype.val_injective _
  rw [e,ent_uni,Fintype.card_coe]

omit [AddCommGroup G] [Module (ZMod 2) G] in
lemma on_mem (u : A.Nonempty) {x : G} (hx : 0 < (unifOn u).p x) : x ∈ A := by
  let : Nonempty A := u.to_subtype
  obtain ⟨y,_,rfl⟩ := (push_pos_iff (uni A).law (fun a : A => (a:G)) x).mp hx
  exact y.2

omit [Module (ZMod 2) G] in
lemma conv_mem (u : A.Nonempty) (j : ℕ) {x : G} (hx : 0 < (conv (unifOn u) j).p x) :
    x ∈ (j+1) • A := by
  induction j generalizing x with
  | zero => rw [zero_add,one_nsmul]; exact on_mem u hx
  | succ j ih =>
    obtain ⟨y,z,rfl,hy,hz⟩ := Point.repr (p:=conv (unifOn u) j) (q:=unifOn u) hx
    rw [add_nsmul _ (j+1) 1,one_nsmul]
    exact Finset.mem_add.mpr ⟨y,ih hy,z,on_mem u hz,rfl⟩

omit [AddCommGroup G] [Module (ZMod 2) G] in
lemma bits_on (u : A.Nonempty) :
    bits (unifOn u) = log (1 / (A.dens : ℝ)) / log 2 := by
  let : Nonempty G := ⟨u.choose⟩
  have pa : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr u)
  have e : (A.dens : ℝ) = (A.card:ℝ) / Fintype.card G := by simp [Finset.dens]
  rw [bits,ent_on,e,one_div,inv_div,log_div (by positivity) pa.ne']

omit [DecidableEq G] [Module (ZMod 2) G] in
theorem overlap (p : Point G) (v : G)
    (hv : ∀ E : G → Bool, |swing p v E| < 1) :
    ∃ x : G, 0 < p.p x ∧ 0 < p.p (v+x) := by
  let A : G → Bool := fun x => decide (0 < p.p x)
  have j : event p.p A = 1 := by
    rw [event_eq,← p.law.2]
    refine sum_congr rfl fun x _ => ?_
    rcases (p.law.1 x).eq_or_lt with e|e
    · simp [← e]
    · simp [A,e,p.law.2]
  by_contra! d
  have k : event p.p (fun x => A (v+x)) = 0 := by
    rw [event_eq]
    refine sum_eq_zero fun x _ => ?_
    rcases (p.law.1 x).eq_or_lt with e|e
    · simp [← e]
    · simp [A,not_lt.mpr (d x e)]
  have a := hv A
  rw [swing,k,j] at a
  norm_num at a

lemma period_mem (u : A.Nonempty) (j : ℕ) (v : G)
    (hv : ∀ E : G → Bool, |swing (conv (unifOn u) j) v E| < 1) :
    v ∈ (2*(j+1)) • A := by
  obtain ⟨x,hx,hy⟩ := overlap _ _ hv
  rw [two_mul,add_nsmul]
  exact Finset.mem_add.mpr ⟨v+x,conv_mem u j hy,x,conv_mem u j hx,by rw [add_assoc,twice_zero,add_zero]⟩

theorem power_form {j : ℕ} {s C : ℝ} (u : A.Nonempty)
    (hs : 0 < s) (hc : 0 < C) (p : PeriodBound j s C) :
    ∃ T : Flat G, (∀ x ∈ T, x ∈ (2*(j+1)) • A) ∧
      (codim T : ℝ) ≤ (4*log 2+C)^s * (log (1 / (A.dens : ℝ)) / log 2)^(1+s) := by
  rw [← bits_on u]
  have l := pos_two
  let a := unifOn u
  have n := bits_nonneg a
  by_cases sm : 4*(bits a*log 2) < 1
  · refine ⟨⊤,fun v _ => period_mem u j v (tiny sm j v),?_⟩
    have z := tax_top (⊤ : Flat G)
    rw [tax,sub_self] at z
    have z' : (codim (⊤ : Flat G) : ℝ) = 0 :=
      (mul_eq_zero.mp z.symm).resolve_right l.ne'
    rw [z']
    change 0 ≤ (4*log 2+C)^s * (bits a)^(1+s)
    positivity
  · obtain ⟨T,c,k⟩ := p G a 1 (by norm_num)
    refine ⟨T,fun v hv => period_mem u j v (k v hv),?_⟩
    rw [one_pow,div_one] at c
    have m : 1+C*bits a ≤ (4*log 2+C)*bits a := by linarith
    have d := mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) m hs.le) n
    refine c.trans (d.trans ?_)
    change bits a * ((4*log 2+C)*bits a)^s ≤ (4*log 2+C)^s*(bits a)^(1+s)
    have nz : bits a ≠ 0 := by
      intro z
      rw [z] at sm
      norm_num at sm
    rw [mul_rpow (by positivity) n,add_comm (1:ℝ) s,rpow_add_one nz]
    exact le_of_eq (by ring)

#print axioms power_form
end Dense50
