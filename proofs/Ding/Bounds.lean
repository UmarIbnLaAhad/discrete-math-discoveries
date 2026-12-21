import Ding.Window
import Mathlib.Data.Finset.Max

namespace Ding

theorem has_max {w : Letter → ℤ} {B : ℤ} (hw : ∀ a, -B ≤ w a ∧ w a ≤ B)
    (n : ℕ) : ∃ i, ∀ j, win w j n ≤ win w i n := by
  classical
  let s := Set.range (fun i => win w i n)
  have hs : s.Finite := by
    refine (Set.finite_Icc (-(n:ℤ)*B) (n*B)).subset ?_
    rintro _ ⟨i,rfl⟩
    exact win_bound hw i n
  have h0 : hs.toFinset.Nonempty :=
    ⟨_, hs.mem_toFinset.mpr (show win w 0 n ∈ s from ⟨0,rfl⟩)⟩
  obtain ⟨a,ha,hm⟩ := hs.toFinset.exists_max_image id h0
  obtain ⟨i,rfl⟩ := hs.mem_toFinset.mp ha
  exact ⟨i, fun j => hm _ (hs.mem_toFinset.mpr ⟨j,rfl⟩)⟩

/-- A rational invariant for two equal-length windows. -/
def Band (x y : ℤ) : Prop :=
  (0 ≤ y ∧ y - 9000 ≤ 3*x ∧ 8*x ≤ 3*y + 24000) ∨
  (y ≤ 0 ∧ 3*y - 24000 ≤ 8*x ∧ 3*x ≤ y + 9000)

theorem band_step {x y a b : ℤ} (h : Band x y) (ha : -360 ≤ a ∧ a ≤ 360)
    (hb : -1008 ≤ b ∧ b ≤ 1008) : Band (y+a) (2*x+2*y+b) := by
  unfold Band at *
  omega

theorem split_digit {e s : ℕ} (hs : s < 4^(e+1)) :
    ∃ a b : ℕ, a < 4 ∧ b < 4^e ∧ s = 4^e*a+b := by
  have pos : 0 < 4^e := Nat.pow_pos (by decide)
  refine ⟨s / 4^e, s % 4^e, ?_, Nat.mod_lt s pos, (Nat.div_add_mod s (4^e)).symm⟩
  rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm, ← pow_succ]
  exact hs

namespace Scale
variable (p : Scale)

noncomputable def anchor (n : ℕ) := (has_max p.x_bound n).choose
noncomputable def winner (n : ℕ) := (has_max p.z_bound n).choose
noncomputable def top (n : ℕ) : ℤ := p.Z (p.winner n) n

theorem X_le (i n : ℕ) : p.X i n ≤ p.X (p.anchor n) n :=
  (has_max p.x_bound n).choose_spec i

theorem Z_le (i n : ℕ) : p.Z i n ≤ p.top n :=
  (has_max p.z_bound n).choose_spec i

theorem band (i j n : ℕ) : Band (p.X i n - p.X j n) (p.Y i n - p.Y j n) := by
  induction n using Nat.strong_induction_on generalizing i j with
  | h n ih =>
    by_cases h : n = 0
    · subst n
      simp [X,Y,Band]
    obtain ⟨k,r,hr,rfl⟩ : ∃ k r : ℕ, r < 4 ∧ n = 4*k+r := ⟨n/4,n%4,by omega,by omega⟩
    obtain ⟨a,s,hs,rfl⟩ : ∃ a s : ℕ, s < 4 ∧ i = 4*a+s := ⟨i/4,i%4,by omega,by omega⟩
    obtain ⟨b,t,ht,rfl⟩ : ∃ b t : ℕ, t < 4 ∧ j = 4*b+t := ⟨j/4,j%4,by omega,by omega⟩
    have A : -360 ≤ edge p.x a k s r - edge p.x b k t r ∧
        edge p.x a k s r - edge p.x b k t r ≤ 360 := by
      have := edge_bound p.x_bound (by decide) a k hs hr
      have := edge_bound p.x_bound (by decide) b k ht hr
      omega
    have B : -1008 ≤ edge p.y a k s r - edge p.y b k t r ∧
        edge p.y a k s r - edge p.y b k t r ≤ 1008 := by
      have := edge_bound p.y_bound (by decide) a k hs hr
      have := edge_bound p.y_bound (by decide) b k ht hr
      omega
    rw [step_x, step_x, step_y, step_y]
    convert band_step (ih k (by omega) a b) A B using 1 <;> ring

/-- A large deficit in X cannot recover at any finer scale, for any two offsets. -/
theorem dominates {i j n : ℕ} (gap : 6000 < p.X i n - p.X j n)
    (e s r : ℕ) (hs : s < 4^(e+1)) (hr : r < 4^(e+1)) :
    p.Z (4^(e+1)*j+s) (4^(e+1)*n+r) < p.Z (4^(e+1)*i+s) (4^(e+1)*n+r) := by
  induction e generalizing i j n s r with
  | zero =>
    simp only [zero_add, pow_one] at *
    rw [step_z, step_z]
    have := edge_bound p.z_bound (by decide) j n hs hr
    have := edge_bound p.z_bound (by decide) i n hs hr
    omega
  | succ e ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := split_digit hs
    obtain ⟨a,b,ha,hb,rfl⟩ := split_digit hr
    have gap' : 6000 < p.X (4*i+u) (4*n+a) - p.X (4*j+u) (4*n+a) := by
      have h := p.band i j n
      unfold Band at h
      rw [step_x,step_x]
      have := edge_bound p.x_bound (by decide) i n hu ha
      have := edge_bound p.x_bound (by decide) j n hu ha
      omega
    convert ih gap' v b hv hb using 2 <;> ring

abbrev Entry := (Letter × Letter × Letter) × ℤ × ℤ

noncomputable def profile (n : ℕ) : Set Entry :=
  {t | ∃ i, p.X (p.anchor n) n - p.X i n ≤ 6000 ∧
     (frame i n, p.X i n - p.X (p.anchor n) n, p.Y i n - p.Y (p.anchor n) n) = t}

theorem finite_profiles : (Set.range p.profile).Finite := by
  have box := (Set.finite_univ (α := Letter × Letter × Letter)).prod
    ((Set.finite_Icc (-6000:ℤ) 0).prod (Set.finite_Icc (-27000:ℤ) 27000))
  refine box.powerset.subset ?_
  rintro _ ⟨n,rfl⟩ _ ⟨i,hi,rfl⟩
  have h := p.band i (p.anchor n) n
  unfold Band at h
  have := p.X_le i n
  refine ⟨Set.mem_univ _, ⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> omega

end Scale
end Ding
