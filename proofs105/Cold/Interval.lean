import Cold.Arithmetic

/-! A finite cover of the unit interval.  A cell either supplies a short
multiple, or is ranked. Ties in the ranking track a rational binary orbit. -/
namespace Cold
open OeisA380328

structure Cover where
  n : Nat
  scale : Nat
  cut : Nat → Nat
  tag : Nat → Nat

def Cover.rk (g : Cover) (i : Nat) := g.tag i / 128 % 16384
def Cover.val (g : Cover) (i : Nat) := g.tag i / 2097152 % 16384
def Cover.free (g : Cover) (i : Nat) := g.tag i % 128 = 0

instance instFree (g : Cover) (i : Nat) : Decidable (g.free i) := by
  unfold Cover.free;infer_instance

def Cover.pass (g : Cover) (i j b : Nat) : Bool :=
  decide (¬g.free j ∨ g.rk j < g.rk i ∨
    (g.rk j = g.rk i ∧ linked (g.val i) (g.val j) b = true))

def Cover.jump (g : Cover) (i b : Nat) : Bool :=
  let xy := (g.tag i / 34359738368) >>> (28*b)
  let l := xy % 16384
  let h := xy / 16384 % 16384
  decide (l ≤ g.n ∧ h ≤ g.n ∧
    (l = 0 ∨ g.cut l + b*g.scale ≤ 2*g.cut i) ∧
    (h = g.n ∨ 2*g.cut (i+1) ≤ g.cut h + b*g.scale)) &&
    allLt (h-l) (fun r => g.pass i (l+r) b)

def good (B m : Nat) := 1 ≤ m ∧ m ≤ B ∧ Nat.gcd m 105 = 1

instance instGood (B m : Nat) : Decidable (good B m) := by
  unfold good;infer_instance

def Cover.exclude (g : Cover) (B S i : Nat) : Bool :=
  let x := g.tag i % 128
  let y := g.tag i / 128 % 128
  let z := g.tag i / 16384 % 128
  let j := g.tag i / 2097152
  let m := x*y*z
  decide (good B x ∧ good B y ∧ good B z ∧
     j*g.scale ≤ m*g.cut i ∧ S*(m*g.cut (i+1)) ≤ (j*S+4)*g.scale)

def Cover.valid (g : Cover) (B S : Nat) : Bool :=
  decide (g.cut 0 = 0 ∧ g.cut g.n = g.scale ∧ 0 < g.scale) &&
  allLt g.n (fun i => decide (g.cut i < g.cut (i+1)) &&
    if g.free i then g.jump i 0 && g.jump i 1 else g.exclude B S i)

def Holds (u B : Nat) := ∀ v, good B v → IsStabilizer u v

variable {g : Cover} {B S u : Nat}

theorem Cover.cell (ok : g.valid B S = true) (i : Nat) (hi : i < g.n) :
    g.cut i < g.cut (i+1) ∧
    (if g.free i then g.jump i 0 && g.jump i 1 else g.exclude B S i) = true := by
  rw [Cover.valid,Bool.and_eq_true] at ok
  have z := allLt_spec ok.2 _ hi
  rw [Bool.and_eq_true,decide_eq_true_eq] at z
  exact z

theorem Cover.sorted (ok : g.valid B S = true) {i j : Nat} (lt : i ≤ j) (hj : j ≤ g.n) :
    g.cut i ≤ g.cut j := by
  induction j with
  | zero => have : i = 0 := by omega
            rw [this];exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega))
      (Nat.le_of_lt (Cover.cell ok j hj).1)

def Cover.inside (g : Cover) (u x i : Nat) :=
  i < g.n ∧ g.cut i*u ≤ x*g.scale ∧ x*g.scale < g.cut (i+1)*u

theorem Cover.find (ok : g.valid B S = true) (x : Nat) (xu : x < u) :
    ∃ i, g.inside u x i := by
  rw [Cover.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  suffices aux : ∀ j, j ≤ g.n → x*g.scale < g.cut j*u → ∃ i, g.inside u x i by
    apply aux g.n (Nat.le_refl _)
    rw [ok.1.2.1,Nat.mul_comm g.scale]
    exact Nat.mul_lt_mul_of_pos_right xu ok.1.2.2
  intro j
  induction j with
  | zero => intro _ lt;rw [ok.1.1,Nat.zero_mul] at lt;omega
  | succ j ih =>
    intro le lt
    rcases Nat.lt_or_ge (x*g.scale) (g.cut j*u) with h|h
    · exact ih (by omega) h
    exact ⟨j,le,h,lt⟩

theorem Cover.short (ok : g.valid B S = true) (known : Holds u B) (hu : 2 ≤ u)
    {x i : Nat} (pos : g.inside u x i) (ex : ¬ g.free i) :
    ∃ h, IsStabilizer u h ∧ S*((h*x)%u) ≤ 4*u := by
  have spec := (Cover.cell ok i pos.1).2
  rw [ite_eq_right ex,Cover.exclude,decide_eq_true_eq] at spec
  let a := g.tag i % 128
  let b := g.tag i / 128 % 128
  let c := g.tag i / 16384 % 128
  let j := g.tag i / 2097152
  let m := a*b*c
  obtain ⟨ha,hb,hc,lo,up⟩ := spec
  have h1 := isStabilizer_mul hu (known a ha) (known b hb)
  have h2 := isStabilizer_mul hu h1 (known c hc)
  rw [Nat.mod_mul_mod] at h2
  refine ⟨m%u,h2,?_⟩
  rw [Nat.mod_mul_mod]
  have low : j*u ≤ m*x := by
    have r := Nat.le_trans (Nat.mul_le_mul_right u lo) (show m*g.cut i*u ≤ m*(x*g.scale) by
      rw [Nat.mul_assoc];exact Nat.mul_le_mul_left m pos.2.1)
    rw [Nat.mul_right_comm j, ← Nat.mul_assoc m] at r
    have sc := ok
    rw [Cover.valid,Bool.and_eq_true,decide_eq_true_eq] at sc
    exact Nat.le_of_mul_le_mul_right r sc.1.2.2
  have high : S*(m*x) ≤ (j*S+4)*u := by
    have le : S*m*(x*g.scale) ≤ S*(m*g.cut (i+1))*u := by
      rw [← Nat.mul_assoc S m, Nat.mul_assoc (S*m)]
      exact Nat.mul_le_mul_left _ (Nat.le_of_lt pos.2.2)
    have h : S*m*(x*g.scale) ≤ (j*S+4)*g.scale*u :=
      Nat.le_trans le (Nat.mul_le_mul_right u up)
    rw [←Nat.mul_assoc (S*m),Nat.mul_assoc S m, Nat.mul_right_comm (j*S+4)] at h
    rw [Cover.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact Nat.le_of_mul_le_mul_right h ok.1.2.2
  have bound : (m*x)%u ≤ m*x - j*u := by
    have e : m*x%u = (m*x-j*u)%u := by
      calc
        m*x%u = (m*x-j*u+j*u)%u := by rw [Nat.sub_add_cancel low]
        _ = _ := Nat.add_mul_mod_self_right _ _ _
    rw [e];exact Nat.mod_le _ _
  have le := Nat.mul_le_mul_left S bound
  rw [Nat.mul_sub,Nat.mul_left_comm S j,←Nat.mul_assoc j] at le
  rw [Nat.add_mul] at high
  omega


theorem Cover.travel (ok : g.valid B S = true) (o : Orbit u)
    {i j n : Nat} (fi : g.free i) (fj : g.free j)
    (wi : g.inside u (o.x n) i) (wj : g.inside u (o.x (n+1)) j) :
    g.rk j < g.rk i ∨
    (g.rk j = g.rk i ∧ linked (g.val i) (g.val j) (o.b n) = true) := by
  have ch := (Cover.cell ok _ wi.1).2
  rw [ite_eq_left fi,Bool.and_eq_true] at ch
  have t : g.jump i (o.b n) = true := by
    have := o.bit n
    rcases (show o.b n = 0 ∨ o.b n = 1 by omega) with h|h
    · rw [h];exact ch.1
    · rw [h];exact ch.2
  rw [Cover.jump,Bool.and_eq_true,decide_eq_true_eq] at t
  let xy := (g.tag i / 34359738368) >>> (28*o.b n)
  let l := xy % 16384
  let h := xy / 16384 % 16384
  obtain ⟨⟨ll,hh,lo,hi⟩,checks⟩ := t
  have eq : 2*(o.x n*g.scale) = o.x (n+1)*g.scale + o.b n*g.scale*u := by
    rw [←Nat.mul_assoc,o.step,Nat.add_mul,Nat.mul_right_comm (o.b n)]
  have jl : l ≤ j := by
    rcases lo with z|lo
    · exact (show l=0 from z) ▸ (Nat.zero_le _) -- lower edge
    apply Classical.byContradiction
    intro neg
    have cut := Nat.mul_le_mul_right u (Cover.sorted ok (show j+1 ≤ l by omega) ll)
    have h1 : (g.cut l+o.b n*g.scale)*u ≤ 2*g.cut i*u := Nat.mul_le_mul_right u lo
    rw [Nat.add_mul,Nat.mul_assoc 2] at h1
    have := wi.2.1
    have := wj.2.2
    omega
  have jh : j < h := by
    rcases hi with z|hi
    · change h = g.n at z
      rw [z];exact wj.1
    apply Classical.byContradiction
    intro neg
    have cut := Nat.mul_le_mul_right u
      (Cover.sorted ok (show h ≤ j by omega) (Nat.le_of_lt wj.1))
    have h1 : 2*g.cut (i+1)*u ≤ (g.cut h+o.b n*g.scale)*u := Nat.mul_le_mul_right u hi
    rw [Nat.add_mul,Nat.mul_assoc 2] at h1
    have := wi.2.2
    have := wj.2.1
    omega
  have a : g.pass i (l+(j-l)) (o.b n) = true :=
    allLt_spec checks (j-l) (show j-l < h-l by omega)
  rw [Nat.add_sub_of_le jl,Cover.pass,decide_eq_true_eq] at a
  exact a.resolve_left (fun no => no fj)

theorem Cover.hit (ok : g.valid B S = true) (known : Holds u B) (hu : 64 < u)
    (odd : u%2=1) (ha : InCleanClosure u a) :
    ∃ h, IsStabilizer u h ∧ S*((h*a)%u) ≤ 4*u := by
  let o := orbit (by omega) odd (unit_of_clean (by omega) ha)
  have ex (n) := Cover.find ok (o.x n) (o.lt n)
  let atN := fun n => Classical.choose (ex n)
  have fit (n) : g.inside u (o.x n) (atN n) := Classical.choose_spec (ex n)
  apply Classical.byContradiction
  intro no
  have free (n) : g.free (atN n) := by
    apply Classical.byContradiction
    intro ban
    obtain ⟨h,hs,le⟩ := Cover.short ok known (by omega) (fit n) ban
    have s2 := isStabilizer_pow (by omega) (isStabilizer_two (by omega : 3 ≤ u) odd) n
    have prod := isStabilizer_mul (by omega) hs s2
    apply no
    refine ⟨_,prod,?_⟩
    rw [Nat.mod_mul_mod,Nat.mul_assoc,←Nat.mul_mod_mod,Nat.mod_mul_mod]
    exact le
  have path (n) := Cover.travel ok o (free n) (free (n+1)) (fit n) (fit (n+1))
  obtain ⟨j,_,flat⟩ := eventually_flat (fun n => g.rk (atN n)) 0
    (fun i _ => (path i).elim Nat.le_of_lt (fun h => Nat.le_of_eq h.1))
  refine no_small_den hu o (fun n => g.val (atN n)) j ?_
  intro i hi
  have same : g.rk (atN (i+1)) = g.rk (atN i) := flat i hi
  exact ((path i).resolve_left (by omega)).2

end Cold
