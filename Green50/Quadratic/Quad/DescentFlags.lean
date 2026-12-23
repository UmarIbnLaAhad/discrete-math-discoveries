module
public import Quad.DescentOpt
public import Quad.DescentThreshold
public import Quad.Adapted
public import Quad.Frobenius

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public noncomputable section
open Finset Module
namespace Quad
namespace Descent

variable {I J : Type} [Fintype I] [Fintype J]
  {K : Type} [Field K] [Algebra F K]

variable {B : T3 I J} {u u' : Basis I K (I → K)} {v v' : Basis J K (J → K)}
  {f f' : I → ℝ} {g g' : J → ℝ}

omit [Algebra F K] [Fintype I] in
lemma in_cut (e : Basis I K (I → K)) (a : I → ℝ) {i : I} {t : ℝ}
    (lt : a i < t) : e i ∈ cut e a t :=
  Submodule.subset_span (Set.mem_image_of_mem e lt)

private lemma first (B : T3 I J) (x y : J → K) (t : ℝ)
    (h : ∀ i, f i < t → ev B (u i) x y = 0) :
    ∀ a ∈ cut u f t, ev B a x y = 0 := by
  intro a ha
  unfold cut at ha
  induction ha using Submodule.span_induction with
  | mem _ ha => obtain ⟨i,hi,rfl⟩ := ha; exact h i hi
  | zero => simp [ev]
  | add a b _ _ ia ib =>
    have e : ev B (a+b) x y = ev B a x y + ev B b x y := by
      simp only [ev,Pi.add_apply,add_mul,sum_add_distrib]
    rw [e,ia,ib,add_zero]
  | smul c a _ ih =>
    have e : ev B (c • a) x y = c * ev B a x y := by
      simp only [ev,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]
    rw [e,ih,mul_zero]

private lemma second (B : T3 I J) (a : I → K) (y : J → K) (t : ℝ)
    (h : ∀ j, g j < t → ev B a (v j) y = 0) :
    ∀ x ∈ cut v g t, ev B a x y = 0 := by
  intro x hx
  unfold cut at hx
  induction hx using Submodule.span_induction with
  | mem _ hx => obtain ⟨j,hj,rfl⟩ := hx; exact h j hj
  | zero => simp [ev]
  | add x z _ _ ix iz =>
    have e : ev B a (x+z) y = ev B a x y + ev B a z y := by
      simp only [ev,Pi.add_apply,mul_add,add_mul,sum_add_distrib]
    rw [e,ix,iz,add_zero]
  | smul c x _ ih =>
    have e : ev B a (c • x) y = c * ev B a x y := by
      simp only [ev,Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        sum_congr rfl fun k _ => by ring
    rw [e,ih,mul_zero]

private lemma third (B : T3 I J) (a : I → K) (x : J → K) (t : ℝ)
    (h : ∀ j, g j < t → ev B a x (v j) = 0) :
    ∀ y ∈ cut v g t, ev B a x y = 0 := by
  intro y hy
  unfold cut at hy
  induction hy using Submodule.span_induction with
  | mem _ hy => obtain ⟨j,hj,rfl⟩ := hy; exact h j hj
  | zero => simp [ev]
  | add y z _ _ iy iz =>
    have e : ev B a x (y+z) = ev B a x y + ev B a x z := by
      simp only [ev,Pi.add_apply,mul_add,add_mul,sum_add_distrib]
    rw [e,iy,iz,add_zero]
  | smul c y _ ih =>
    have e : ev B a x (c • y) = c * ev B a x y := by
      simp only [ev,Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        sum_congr rfl fun k _ => by ring
    rw [e,ih,mul_zero]

theorem Feasible.rect (h : Feasible B u v f g) {a b c : ℝ} (bound : a+b+c ≤ 1) :
    Rect B (cut u f a) (cut v g b) (cut v g c) := by
  intro z hz x hx y hy
  apply first B x y a _ z hz
  intro i hi
  apply second B (u i) y b _ x hx
  intro j hj
  apply third B (u i) (v j) c _ y hy
  intro k hk
  by_contra hn
  linarith only [h i j k hn,hi,hj,hk,bound]

theorem Feasible.transport (h : Feasible B u v f g)
    (e : ∀ t, cut u' f' t = cut u f t) (d : ∀ t, cut v' g' t = cut v g t) :
    Feasible B u' v' f' g' := by
  intro i j k hne
  by_contra! hlt
  let δ := (1-(f' i+g' j+g' k))/3
  have hp : 0 < δ := by unfold δ; linarith only [hlt]
  have hr := h.rect (a:=f' i+δ) (b:=g' j+δ) (c:=g' k+δ)
    (by unfold δ; linarith)
  rw [← e,← d,← d] at hr
  exact hne (hr _ (in_cut u' f' (lt_add_of_pos_right _ hp))
    _ (in_cut v' g' (lt_add_of_pos_right _ hp))
    _ (in_cut v' g' (lt_add_of_pos_right _ hp)))

theorem Best.transport (h : Best B u v f g) (p : Equiv.Perm I) (q : Equiv.Perm J)
    (e : ∀ t, cut u' (f ∘ p) t = cut u f t)
    (d : ∀ t, cut v' (g ∘ q) t = cut v g t) :
    Best B u' v' (f ∘ p) (g ∘ q) := by
  refine ⟨⟨fun _ => h.1.f0 _,fun _ => h.1.f1 _,fun _ => h.1.g0 _,fun _ => h.1.g1 _,
    h.1.cost.perm p q,h.1.ok.transport e d⟩,?_⟩
  rw [score_perm]
  exact h.2

/-- The common adapted bases make the two minimizing weight lists
comparable inside a single convex polytope. -/
theorem Best.unique (h : Best B u v f g) (h' : Best B u' v' f' g') :
    (∀ t, cut u f t = cut u' f' t) ∧ (∀ t, cut v g t = cut v' g' t) := by
  obtain ⟨a,p,p',ep,ep'⟩ := common_cut u u' f f'
  obtain ⟨b,q,q',eq,eq'⟩ := common_cut v v' g g'
  obtain ⟨he,hd⟩ := best_same (h.transport p q ep eq) (h'.transport p' q' ep' eq')
  exact ⟨fun t => by rw [← ep,← ep',he],fun t => by rw [← eq,← eq',hd]⟩

variable [IsAlgClosed K] [CharP K 2]

omit [IsAlgClosed K] in
private lemma ev_frob (B : T3 I J) (a : I → K) (x y : J → K) :
    ev B (fun i => a i ^2) (fun i => x i ^2) (fun i => y i ^2) = (ev B a x y)^2 := by
  have e (c : F) : (algebraMap F K c)^2 = algebraMap F K c := by rw [← map_pow,sq,square]
  rw [← frobenius_def]
  simp only [ev,map_sum,map_mul,frobenius_def,e]

theorem Best.frob (h : Best B u v f g) : Best B (frobBasis u) (frobBasis v) f g := by
  refine ⟨⟨h.1.f0,h.1.f1,h.1.g0,h.1.g1,h.1.cost,?_⟩,h.2⟩
  intro i j k hn
  apply h.1.ok i j k
  intro he
  apply hn
  have eu (a : I) : frobBasis u a = fun i => (u a i)^2 := funext fun i => frobBasis_apply _ _ _
  have ev' (a : J) : frobBasis v a = fun i => (v a i)^2 := funext fun i => frobBasis_apply _ _ _
  rw [eu,ev',ev',ev_frob,he]
  norm_num

omit [Algebra F K] [Fintype I] in
lemma frob_stable (t : ℝ) (h : cut u f t = cut (frobBasis u) f t) :
    ∀ x ∈ cut u f t, (fun i => x i ^ 2) ∈ cut u f t := by
  intro x hx
  rw [h]
  unfold cut at hx
  induction hx using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨j,hj,rfl⟩ := hv
    have e : (fun i => (u j i)^2) = frobBasis u j :=
      funext fun i => (frobBasis_apply _ _ _).symm
    rw [e]
    exact in_cut _ _ hj
  | zero =>
    simp only [Pi.zero_apply,zero_pow (by decide : 2 ≠ 0)]
    exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    have e : (fun i => ((x+y) i)^2) = (fun i => (x i)^2) + (fun i => (y i)^2) :=
      funext fun i => add_pow_char _ _ 2
    rw [e]
    exact Submodule.add_mem _ ihx ihy
  | smul c x _ ih =>
    have e : (fun i => ((c • x) i)^2) = c^2 • (fun i => (x i)^2) :=
      funext fun i => mul_pow _ _ 2
    rw [e]
    exact Submodule.smul_mem _ _ ih

theorem Best.descend (h : Best B u v f g) : BaseBound B := by
  have hc := h.1.cost
  unfold Cost at hc
  obtain ⟨t,ht⟩ := threshold f g h.1.g0 (by linarith only [hc])
  obtain ⟨a,b⟩ := h.unique h.frob
  refine frob_rect B (cut u f t) (cut v g ((1-t)/2))
    (frob_stable _ (a _)) (frob_stable _ (b _)) ?_ (h.1.ok.rect (by linarith))
  rw [dim_cut,cod_cut]
  exact ht

end Descent
end Quad

#print axioms Quad.Descent.Best.descend
