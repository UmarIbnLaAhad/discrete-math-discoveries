module
public import Dense50.Blend
public import Dense50.Projection
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Iterate the self-convolution estimate for consecutive convolution powers.
Index j counts additions, so foldLaw P j uses exactly j+1 terms. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

def foldLaw (P : LawFam G) : ℕ → LawFam G
  | 0 => P
  | j+1 => addLaw (foldLaw P j) P

lemma fits_fold {S : Flat G} {P : LawFam G} (hp : Fits P S) (j : ℕ) :
    Fits (foldLaw P j) S := by
  induction j with
  | zero => exact hp
  | succ j ih => exact fits_sum ih hp

lemma push_fold (P : LawFam G) (T : Flat G) (j : ℕ) :
    pushFam (foldLaw P j) T = foldLaw (pushFam P T) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [foldLaw,foldLaw,add_push,ih]

def expo (β : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => (expo β j + 1) * β

lemma expo_nonneg {β : ℝ} (hβ : 0 < β) (j : ℕ) : 0 ≤ expo β j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [expo]; positivity

def FoldBound (j : ℕ) (β C : ℝ) : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module (ZMod 2) E],
    ∀ (S : Flat E) (P : LawFam E) (l : ℝ), Fits P S → 0 < l → l ≤ 1 →
    Spread S P l → h S (foldLaw P j) ≤ C*l^expo β j*h S P

def AllInput :=
  ∀ (E : Type) [AddCommGroup E] [Fintype E] [DecidableEq E] [Module (ZMod 2) E], Input E

theorem powers (q : AllInput) {β : ℝ} (hβ : 0 < β) (hb : β < 1) (j : ℕ) :
    ∃ D : ℝ, 0 < D ∧ FoldBound j β D := by
  obtain ⟨B,hB,k⟩ := contraction hβ hb
  induction j with
  | zero =>
    refine ⟨1,by norm_num,?_⟩
    intro E _ _ _ _ S P l hp hl hu sp
    simp [expo,foldLaw]
  | succ j ih =>
    obtain ⟨D,hD,e⟩ := ih
    refine ⟨4*B*(D+1)^β*(D+1),by positivity,?_⟩
    intro E _ _ _ _ S P l hp hl hu sp
    let w := l^expo β j
    have pw : 0 < w := rpow_pos_of_pos hl _
    have uw : w ≤ 1 := rpow_le_one hl.le hu (expo_nonneg hβ j)
    have sr : Spread S (foldLaw P j) (D*(w*l)) := by
      intro T ht
      have c := e (E ⧸ T) _ _ l (fits_push hp ht) hl hu (spread_push sp ht)
      rw [← push_fold,h_push _ ht,h_push _ ht] at c
      exact c.trans (by
        have k' := mul_le_mul_of_nonneg_left (sp T ht) (show 0 ≤ D*w by positivity)
        change D*w*profile S P T ≤ D*(w*l)*tax S T
        linarith only [k'])
    have a := asymm (q E) hp (fits_fold hp j) pw uw hl hD hB k sp sr (e E S P l hp hl hu sp)
    rw [foldLaw,expo,rpow_mul hl.le,rpow_add_one hl.ne']
    exact a

#print axioms powers
end Dense50
