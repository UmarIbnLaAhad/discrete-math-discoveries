module
public import Support50.Convolution
public import Support50.Polynomial
public import Support50.Packing
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
/-! A three-set version and its equal-set special case. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section

open Finset
namespace Support50

open MvPolynomial
open scoped Pointwise
variable {n : ℕ} {A B C : Finset (V n)}

lemma good_pivots (a : A.Nonempty) : Good univ (pivots A) :=
  ⟨(Finset.card_pos.mpr a).trans_le (pivots_card _),fun S _ => subset_univ S,pivots_closed _⟩

lemma Supported.conv (A B : Finset (V n)) {f g : Cube n}
    (a : Supported A f) (b : Supported B g) :
    Supported (A+B) (conv f g) := by
  intro z hz
  obtain ⟨x,y,hx,hy,rfl⟩ := conv_support hz
  exact Finset.mem_add.mpr ⟨x,a x hx,y,b y hy,rfl⟩

lemma weight_to_degree {r d m : ℕ} (h : (m:ℝ)*H^n ≤ 8^n*H^r)
    (b : r ≤ n) (k : d ≤ n-r) : H^d*m ≤ 8^n := by
  have hp := H_pos
  apply le_of_mul_le_mul_right _ (show 0 < H^r by positivity)
  calc
    _ = (m:ℝ)*H^(d+r) := by rw [pow_add]; ring
    _ ≤ (m:ℝ)*H^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H_one (by omega)) (Nat.cast_nonneg m)
    _ ≤ _ := h

theorem three_sets (a : A.Nonempty) (b : B.Nonempty) (c : C.Nonempty) :
    ∃ p : Poly n, (∃ x, eval x p ≠ 0) ∧
      (∀ z, eval z p ≠ 0 → z ∈ A+B+C) ∧
      H^p.totalDegree * ((A.card * B.card * C.card:ℕ):ℝ) ≤ 8^n := by
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,sz⟩ := disjoint_cover univ _ _ _
    (good_pivots a) (good_pivots b) (good_pivots c)
  obtain ⟨f,hf,xf⟩ := mem_pivots.mp hx
  obtain ⟨g,hg,yg⟩ := mem_pivots.mp hy
  obtain ⟨u,hu,zu⟩ := mem_pivots.mp hz
  have w := (xf.conv yg xy).conv zu (Finset.disjoint_union_left.mpr ⟨xz,yz⟩)
  have s := Supported.conv _ _ (Supported.conv _ _ hf hg) hu
  refine ⟨_,w.nonzero,fun v hv => s v (by rw [poly_eval] at hv; exact hv),?_⟩
  have e : ((x ∪ y) ∪ z).card = x.card + y.card + z.card := by
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨xz,yz⟩),
        card_union_of_disjoint xy]
  have p := Nat.mul_le_mul (Nat.mul_le_mul (pivots_card A) (pivots_card B)) (pivots_card C)
  rw [← e,card_univ,Fintype.card_fin] at sz
  have hp := H_pos
  have k := (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr p)
    (show 0 ≤ H^n by positivity)).trans sz
  exact weight_to_degree k (by simpa using card_le_univ (x ∪ y ∪ z)) w.degree

theorem threefold (a : A.Nonempty) :
    ∃ p : Poly n, (∃ x, eval x p ≠ 0) ∧
      (∀ z, eval z p ≠ 0 → z ∈ (3:ℕ) • A) ∧
      H^p.totalDegree * (A.card:ℝ)^3 ≤ 8^n := by
  obtain ⟨p,h,k,l⟩ := three_sets a a a
  refine ⟨p,h,?_,?_⟩
  · simpa only [show (3:ℕ) = 2+1 by rfl,add_nsmul,one_nsmul,two_nsmul] using k
  · push_cast at l
    rw [show (A.card:ℝ)^3=(A.card:ℝ)*A.card*A.card by ring]
    exact l

#print axioms three_sets
#print axioms threefold
