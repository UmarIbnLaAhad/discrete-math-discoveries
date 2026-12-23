module
public import Quad.Descent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
@[expose] public noncomputable section
open Finset Module Quad Quad.Descent
namespace Cubic
namespace Flag

/-! Optimization over all bases with a joint codimension budget. -/
variable {I J : Type} [Fintype I] [Fintype J]
  {K : Type} [Field K] [Algebra F K]

structure Within (B : T3 I J) (r : ℝ) (u : Basis I K (I → K))
    (v : Basis J K (J → K)) (f : I → ℝ) (g : J → ℝ) : Prop where
  f0 : ∀ i, 0 ≤ f i
  f1 : ∀ i, f i ≤ 1
  g0 : ∀ j, 0 ≤ g j
  g1 : ∀ j, g j ≤ 1
  budget : (∑ i, f i) + (∑ j, g j) ≤ r
  ok : Feasible B u v f g

def Optimal (B : T3 I J) (r : ℝ) (u : Basis I K (I → K)) (v : Basis J K (J → K))
    (f : I → ℝ) (g : J → ℝ) : Prop :=
  Within B r u v f g ∧ ∀ (a : Basis I K (I → K)) (b : Basis J K (J → K))
    c d, Within B r a b c d → score f g ≤ score c d

private def candidates (K : Type) [Field K] [Algebra F K] (B : T3 I J) (r : ℝ) :
    Set ((I → ℝ) × (J → ℝ)) :=
  {p | ∃ (u : Basis I K (I → K)) (v : Basis J K (J → K)), Within B r u v p.1 p.2}

/-- The bases range over an infinite set, but the nonvanishing patterns
of their tensor entries range over a finite set. -/
private lemma compact_candidates (K : Type) [Field K] [Algebra F K] (B : T3 I J) (r : ℝ) :
    IsCompact (candidates K B r) := by
  classical
  let bound : Set ((I → ℝ) × (J → ℝ)) :=
    {p | (∑ i, p.1 i) + (∑ j, p.2 j) ≤ r}
  let support (u : Basis I K (I → K)) (v : Basis J K (J → K)) : Set (I × J × J) :=
    {p | ev B (u p.1) (v p.2.1) (v p.2.2) ≠ 0}
  let patterns := {s | ∃ u v, s = support u v}
  let region (s : Set (I × J × J)) : Set ((I → ℝ) × (J → ℝ)) :=
    ⋂ a : s, {p | 1 ≤ p.1 a.val.1 + p.2 a.val.2.1 + p.2 a.val.2.2}
  have eq : candidates K B r =
      (Set.Icc 0 1 ∩ bound) ∩ (⋃ s ∈ patterns, region s) := by
    ext p
    constructor
    · rintro ⟨u,v,h⟩
      refine ⟨⟨⟨⟨h.f0,h.g0⟩,⟨h.f1,h.g1⟩⟩,h.budget⟩,?_⟩
      refine Set.mem_iUnion₂.mpr ⟨support u v,⟨u,v,rfl⟩,?_⟩
      exact Set.mem_iInter.mpr (fun a => h.ok _ _ _ a.property)
    · rintro ⟨⟨⟨⟨f0,g0⟩,⟨f1,g1⟩⟩,hc⟩,h⟩
      obtain ⟨s,⟨u,v,rfl⟩,hs⟩ := Set.mem_iUnion₂.mp h
      refine ⟨u,v,f0,f1,g0,g1,hc,fun i j k hn => ?_⟩
      exact Set.mem_iInter.mp hs ⟨(i,j,k),hn⟩
  have hb : IsClosed bound := by
    unfold bound
    apply isClosed_le _ continuous_const
    fun_prop
  have hreg (s) : IsClosed (region s) := by
    refine isClosed_iInter (fun a => isClosed_le continuous_const ?_)
    fun_prop
  rw [eq]
  exact (isCompact_Icc.inter_right hb).inter_right
    (patterns.toFinite.isClosed_biUnion (fun s _ => hreg s))

variable {B : T3 I J} {r : ℝ} {u u' : Basis I K (I → K)} {v v' : Basis J K (J → K)}
  {f f' : I → ℝ} {g g' : J → ℝ}

theorem optimal_exists (h : Within B r u v f g) :
    ∃ u' v' f' g', Optimal (K:=K) B r u' v' f' g' := by
  have hn : (candidates K B r).Nonempty := ⟨(f,g),u,v,h⟩
  have hc : Continuous (fun z : (I → ℝ) × (J → ℝ) => score z.1 z.2) := by
    unfold score
    fun_prop
  obtain ⟨⟨a,b⟩,⟨e,d,h'⟩,hm⟩ := (compact_candidates K B r).exists_isMinOn hn hc.continuousOn
  refine ⟨e,d,a,b,h',?_⟩
  intro u' v' f' g' ht
  exact hm (show (f',g') ∈ candidates K B r from ⟨u',v',ht⟩)

private def avg (f f' : I → ℝ) (i : I) := (f i + f' i) / 2

private lemma within_avg (x : Within B r u v f g) (y : Within B r u v f' g') :
    Within B r u v (avg f f') (avg g g') := by
  refine ⟨fun i => by unfold avg; linarith only [x.f0 i,y.f0 i],
    fun i => by unfold avg; linarith only [x.f1 i,y.f1 i],
    fun j => by unfold avg; linarith only [x.g0 j,y.g0 j],
    fun j => by unfold avg; linarith only [x.g1 j,y.g1 j],?_,?_⟩
  · simp only [avg,← sum_div,sum_add_distrib]
    linarith only [x.budget,y.budget]
  · intro i j k hn
    unfold avg
    linarith only [x.ok i j k hn,y.ok i j k hn]

private lemma avg_identity (a b : I → ℝ) :
    4*(∑ i, (avg a b i)^2) + (∑ i, (a i-b i)^2) =
    2*(∑ i, a i^2)+2*(∑ i, b i^2) := by
  simp only [mul_sum,← sum_add_distrib,avg]
  exact sum_congr rfl fun i _ => by ring

private lemma no_gap (a b : I → ℝ) (h : (∑ i, (a i-b i)^2) ≤ 0) : a = b := by
  funext i
  have hi := (single_le_sum (f:=fun j => (a j - b j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))

/-- The mean of two feasible weights is feasible in a fixed basis.
Strict convexity makes the minimizing weights unique in that basis. -/
private lemma same_weights (x : Optimal B r u v f g) (y : Optimal B r u v f' g') :
    f=f' ∧ g=g' := by
  have ht := within_avg x.1 y.1
  have hx := x.2 _ _ _ _ ht
  have hy := y.2 _ _ _ _ ht
  unfold score at hx hy
  have h₁ : 0 ≤ ∑ i, (f i-f' i)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have h₂ : 0 ≤ ∑ j, (g j-g' j)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  constructor
  · apply no_gap
    linarith only [hx,hy,avg_identity f f',avg_identity g g',h₂]
  · apply no_gap
    linarith only [hx,hy,avg_identity f f',avg_identity g g',h₁]

private lemma Optimal.move (h : Optimal B r u v f g) (p : Equiv.Perm I) (q : Equiv.Perm J)
    (e : ∀ t, cut u' (f ∘ p) t = cut u f t)
    (d : ∀ t, cut v' (g ∘ q) t = cut v g t) :
    Optimal B r u' v' (f ∘ p) (g ∘ q) := by
  refine ⟨⟨fun _ => h.1.f0 _,fun _ => h.1.f1 _,fun _ => h.1.g0 _,fun _ => h.1.g1 _,
    ?_,h.1.ok.transport e d⟩,?_⟩
  · simp only [Function.comp_apply,Equiv.sum_comp]
    exact h.1.budget
  · rw [score_perm]
    exact h.2

/-- Compare flags in a common adapted basis rather than comparing the
original bases themselves. -/
theorem Optimal.unique (x : Optimal B r u v f g) (y : Optimal B r u' v' f' g') :
    (∀ t, cut u f t = cut u' f' t) ∧ (∀ t, cut v g t = cut v' g' t) := by
  obtain ⟨a,p,p',ep,ep'⟩ := common_cut u u' f f'
  obtain ⟨b,q,q',eq,eq'⟩ := common_cut v v' g g'
  obtain ⟨he,hd⟩ := same_weights (x.move p q ep eq) (y.move p' q' ep' eq')
  exact ⟨fun t => by rw [← ep,← ep',he],fun t => by rw [← eq,← eq',hd]⟩

theorem Optimal.frobenius [IsAlgClosed K] [CharP K 2] (h : Optimal B r u v f g) :
    Optimal B r (frobBasis u) (frobBasis v) f g := by
  refine ⟨⟨h.1.f0,h.1.f1,h.1.g0,h.1.g1,h.1.budget,?_⟩,h.2⟩
  intro i j k hn
  apply h.1.ok i j k
  intro he
  apply hn
  have e (c : F) : (algebraMap F K c)^2 = algebraMap F K c := by rw [← map_pow,sq,square]
  have hfr : ev B (frobBasis u i) (frobBasis v j) (frobBasis v k) =
      (ev B (u i) (v j) (v k))^2 := by
    rw [← frobenius_def]
    simp only [ev,map_sum,map_mul,frobenius_def,frobBasis_apply,e]
  rw [hfr,he]
  norm_num

end Flag
end Cubic
