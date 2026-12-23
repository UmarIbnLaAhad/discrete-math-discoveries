module
public import Dense50.Blocks
/-! Pack equal independent subblocks inside one primary block. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50.Lower
variable {I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] [DecidableEq D]

def joinEquiv (e : D × J ≃ I) : (D → Cube J) ≃ Cube I where
  toFun x i := x (e.symm i).1 (e.symm i).2
  invFun y d j := y (e (d,j))
  left_inv x := by funext d j; simp
  right_inv y := by funext i; simp

def part (e : D × J ≃ I) (s : Finset I) (d : D) : Finset J :=
  univ.filter (fun j => e (d,j) ∈ s)

omit [DecidableEq J] [DecidableEq D] in
lemma wal_join (e : D × J ≃ I) (s : Finset I) (x : D → Cube J) :
    wal s (joinEquiv e x) = ∏ d, wal (part e s d) (x d) := by
  let f (i : I) := if i ∈ s then sg (joinEquiv e x i) else 1
  have a : (∏ i, f i) = wal s (joinEquiv e x) := by
    simp only [f,←prod_filter]
    simp [wal]
  rw [←a,←Equiv.prod_comp e f,Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  simp only [wal,part,prod_filter]
  simp [f,joinEquiv]

def assembly (e : D × J ≃ I) (A : Finset (Cube J)) : Finset (Cube I) :=
  (setBlocks D A).map (joinEquiv e).toEmbedding

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma assembly_ne (e : D × J ≃ I) {A : Finset (Cube J)} (h : A.Nonempty) :
    (assembly e A).Nonempty := (blocks_ne D h).map

lemma fourier_assemble (e : D × J ≃ I) {A : Finset (Cube J)} (h : A.Nonempty)
    (s : Finset I) : fourier (unifOn (assembly_ne e h)) s =
      ∏ d, fourier (unifOn h) (part e s d) := by
  change expect (unifOn (A:=(setBlocks D A).map (joinEquiv e).toEmbedding)
    (blocks_ne D h).map) _ = _
  rw [unif_map (blocks_ne D h) (joinEquiv e),unif_blocks D h]
  simp only [wal_join]
  exact block_factor (unifOn h) (fun d => wal (part e s d))

lemma singleton_assemble (e : D × J ≃ I) {A : Finset (Cube J)} (h : A.Nonempty)
    {a : ℝ} (ha : ∀ j : J, fourier (unifOn h) {j} = a) (i : I) :
    fourier (unifOn (assembly_ne e h)) {i} = a := by
  obtain ⟨⟨d,j⟩,rfl⟩ := e.surjective i
  rw [fourier_assemble e h,prod_eq_single d]
  · rw [show part e {e (d,j)} d = {j} by ext k; simp [part]]
    exact ha _
  · intro u _ hu
    rw [show part e {e (d,j)} u = ∅ by ext k; simp [part,hu]]
    rw [fourier,show wal (∅ : Finset J) = fun _ => 1 by funext x; simp [wal],expect_one]
  · simp

lemma fourier_bound (p : Point (Cube J)) (s : Finset J) : |fourier p s| ≤ 1 := by
  unfold fourier expect
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have w (x : Cube J) : |wal s x| = 1 := by
    simp only [wal,Finset.abs_prod]
    apply prod_eq_one
    intro i _
    unfold sg
    split <;> simp
  refine le_trans (sum_le_sum (g:=fun x => p.p x) ?_) p.law.2.le
  intro x _
  rw [abs_mul,abs_of_nonneg (p.law.1 x),w,mul_one]

lemma cap_assemble (e : D × J ≃ I) {A : Finset (Cube J)} (h : A.Nonempty)
    {a : ℝ} (ha : ∀ s : Finset J, s.Nonempty → |fourier (unifOn h) s| ≤ a)
    {s : Finset I} (hs : s.Nonempty) : |fourier (unifOn (assembly_ne e h)) s| ≤ a := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨⟨d,j⟩,rfl⟩ := e.surjective x
  have e' : j ∈ part e s d := by simpa [part] using hx
  rw [fourier_assemble e h,←mul_prod_erase _ _ (mem_univ d),abs_mul,Finset.abs_prod]
  refine le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_) (ha _ ⟨j,e'⟩)
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => fourier_bound (unifOn h) _)

#print axioms cap_assemble
end Dense50.Lower
