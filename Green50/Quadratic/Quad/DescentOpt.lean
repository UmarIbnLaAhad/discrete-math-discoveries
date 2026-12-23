module
public import Quad.Tensor

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public noncomputable section
open Finset Module
namespace Quad
namespace Descent

variable {I J : Type} [Fintype I] [Fintype J]
  {K : Type} [Field K] [Algebra F K]

/-- Reserving one unit of slack makes the feasible set compact. -/
def Cost (f : I → ℝ) (g : J → ℝ) : Prop :=
  12*(∑ i, f i) + 2*(∑ j, g j) + 1 ≤ 12*Fintype.card I

def Feasible (B : T3 I J) (u : Basis I K (I → K)) (v : Basis J K (J → K))
    (f : I → ℝ) (g : J → ℝ) : Prop :=
  ∀ i j k, ev B (u i) (v j) (v k) ≠ 0 → 1 ≤ f i + g j + g k

structure Trial (B : T3 I J) (u : Basis I K (I → K)) (v : Basis J K (J → K))
    (f : I → ℝ) (g : J → ℝ) : Prop where
  f0 : ∀ i, 0 ≤ f i
  f1 : ∀ i, f i ≤ 1
  g0 : ∀ j, 0 ≤ g j
  g1 : ∀ j, g j ≤ 1
  cost : Cost f g
  ok : Feasible B u v f g

def score (f : I → ℝ) (g : J → ℝ) : ℝ := (∑ i, (f i)^2) + ∑ j, (g j)^2

def Best (B : T3 I J) (u : Basis I K (I → K)) (v : Basis J K (J → K))
    (f : I → ℝ) (g : J → ℝ) : Prop :=
  Trial B u v f g ∧ ∀ (u' : Basis I K (I → K)) (v' : Basis J K (J → K))
    f' g', Trial B u' v' f' g' → score f g ≤ score f' g'

private def allowed (K : Type) [Field K] [Algebra F K] (B : T3 I J) :
    Set ((I → ℝ) × (J → ℝ)) :=
  {p | ∃ (u : Basis I K (I → K)) (v : Basis J K (J → K)), Trial B u v p.1 p.2}

private def pattern (B : T3 I J) (u : Basis I K (I → K)) (v : Basis J K (J → K)) :
    Set (I × J × J) :=
  {p | ev B (u p.1) (v p.2.1) (v p.2.2) ≠ 0}

private def patterns (K : Type) [Field K] [Algebra F K] (B : T3 I J) : Set (Set (I × J × J)) :=
  {s | ∃ (u : Basis I K (I → K)) (v : Basis J K (J → K)), s = pattern B u v}

private def poly (s : Set (I × J × J)) : Set ((I → ℝ) × (J → ℝ)) :=
  {p | ∀ i j k, (i,j,k) ∈ s → 1 ≤ p.1 i + p.2 j + p.2 k}

omit [Fintype I] [Fintype J] in
private lemma poly_closed (s : Set (I × J × J)) : IsClosed (poly s) := by
  have e : poly s = ⋂ a : s, {p : (I → ℝ) × (J → ℝ) |
      1 ≤ p.1 a.val.1 + p.2 a.val.2.1 + p.2 a.val.2.2} := by
    ext p
    rw [Set.mem_iInter]
    exact ⟨fun h a => h _ _ _ a.2, fun h i j k ha => h ⟨(i,j,k),ha⟩⟩
  rw [e]
  refine isClosed_iInter fun a => isClosed_le continuous_const ?_
  fun_prop

private lemma allowed_compact (K : Type) [Field K] [Algebra F K] (B : T3 I J) :
    IsCompact (allowed K B) := by
  classical
  let bound : Set ((I → ℝ) × (J → ℝ)) := {p | Cost p.1 p.2}
  have same : allowed K B = (Set.Icc 0 1 ∩ bound) ∩
      (⋃ s ∈ patterns K B, poly s) := by
    ext p
    constructor
    · rintro ⟨u,v,h⟩
      refine ⟨⟨⟨⟨h.f0,h.g0⟩,⟨h.f1,h.g1⟩⟩,h.cost⟩,?_⟩
      exact Set.mem_iUnion₂.mpr ⟨pattern B u v,⟨u,v,rfl⟩,h.ok⟩
    · rintro ⟨⟨⟨⟨f0,g0⟩,⟨f1,g1⟩⟩,hc⟩,h⟩
      obtain ⟨s,⟨u,v,rfl⟩,hs⟩ := Set.mem_iUnion₂.mp h
      exact ⟨u,v,f0,f1,g0,g1,hc,hs⟩
  have hb : IsClosed bound := by
    unfold bound Cost
    apply isClosed_le _ continuous_const
    fun_prop
  rw [same]
  exact (isCompact_Icc.inter_right hb).inter_right
    ((patterns K B).toFinite.isClosed_biUnion fun s _ => poly_closed s)

theorem best_exists {B : T3 I J} {u : Basis I K (I → K)} {v : Basis J K (J → K)}
    {f : I → ℝ} {g : J → ℝ} (h : Trial B u v f g) :
    ∃ u' v' f' g', Best (K:=K) B u' v' f' g' := by
  have hn : (allowed K B).Nonempty := ⟨(f,g),u,v,h⟩
  have hc : Continuous (fun z : (I → ℝ) × (J → ℝ) => score z.1 z.2) := by
    unfold score
    fun_prop
  obtain ⟨⟨a,b⟩,⟨e,d,h'⟩,hm⟩ := (allowed_compact K B).exists_isMinOn hn hc.continuousOn
  refine ⟨e,d,a,b,h',?_⟩
  intro u' v' f' g' ht
  exact hm (show (f',g') ∈ allowed K B from ⟨u',v',ht⟩)

variable {B : T3 I J} {u : Basis I K (I → K)} {v : Basis J K (J → K)}
  {f f' : I → ℝ} {g g' : J → ℝ}

lemma Cost.perm (h : Cost f g) (p : Equiv.Perm I) (q : Equiv.Perm J) :
    Cost (f ∘ p) (g ∘ q) := by
  unfold Cost
  simp only [Function.comp_apply,Equiv.sum_comp]
  exact h

lemma score_perm (f : I → ℝ) (g : J → ℝ) (p : Equiv.Perm I) (q : Equiv.Perm J) :
    score (f ∘ p) (g ∘ q) = score f g :=
  congrArg₂ (· + ·) (Equiv.sum_comp p (fun i => f i ^2)) (Equiv.sum_comp q (fun j => g j ^2))

private def mid (f f' : I → ℝ) (i : I) := (f i + f' i)/2

private lemma mid_trial (x : Trial B u v f g) (y : Trial B u v f' g') :
    Trial B u v (mid f f') (mid g g') := by
  refine ⟨fun i => by unfold mid; linarith only [x.f0 i,y.f0 i],
    fun i => by unfold mid; linarith only [x.f1 i,y.f1 i],
    fun j => by unfold mid; linarith only [x.g0 j,y.g0 j],
    fun j => by unfold mid; linarith only [x.g1 j,y.g1 j],?_,?_⟩
  · have x' := x.cost
    have y' := y.cost
    unfold Cost at *
    simp only [mid,← sum_div,sum_add_distrib]
    linarith only [x',y']
  · intro i j k h
    unfold mid
    linarith only [x.ok i j k h,y.ok i j k h]

private lemma mid_eq (f f' : I → ℝ) :
    4*(∑ i, (mid f f' i)^2) + (∑ i, (f i-f' i)^2) =
    2*(∑ i, f i^2)+2*(∑ i, f' i^2) := by
  simp only [mul_sum,← sum_add_distrib,mid]
  exact sum_congr rfl fun i _ => by ring

lemma best_same (x : Best B u v f g) (y : Best B u v f' g') : f=f' ∧ g=g' := by
  have h := mid_trial x.1 y.1
  have h₁ := x.2 _ _ _ _ h
  have h₂ := y.2 _ _ _ _ h
  unfold score at h₁ h₂
  have h₃ : 0 ≤ ∑ i, (f i-f' i)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have h₄ : 0 ≤ ∑ j, (g j-g' j)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have eq : ∀ (A : Type) [Fintype A] (a b : A → ℝ), (∑ i, (a i-b i)^2) ≤ 0 → a=b := by
    intro A _ a b he
    funext i
    have ha := (single_le_sum (f:=fun j => (a j - b j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans he
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ha (sq_nonneg _)))
  constructor
  · apply eq
    linarith only [h₁,h₂,mid_eq f f',mid_eq g g',h₄]
  · apply eq
    linarith only [h₁,h₂,mid_eq f f',mid_eq g g',h₃]

end Descent
end Quad

#print axioms Quad.Descent.best_exists
#print axioms Quad.Descent.best_same
