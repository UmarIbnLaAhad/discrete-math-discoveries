module
public import Dense50.TrialLifts
import all Dense50.TrialLifts
import all Dense50.Trial

/-! Entropy submodularity for an arbitrary positive number of conditional trials. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Sharp.FB Finset
open scoped Classical
namespace Dense50
open Family

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

namespace Repeated

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The first coordinate consists of the differences from the representative,
the second is the representative. -/
private def tree (a : Point D) (r : D → Point G) : Point (D × G) :=
  ⟨joint a.p (fun d => (r d).p), a.law.jointLaw (fun d => (r d).law)⟩

private def extend (z : (D × G) × G) : (D × G) × G :=
  ((z.1.1,z.1.2+z.2),z.1.2)

omit [Fintype D] [DecidableEq D] [Fintype G] [DecidableEq G] [Module (ZMod 2) G] in
private lemma extend_inj : Function.Injective (extend (G := G) (D := D)) := by
  rintro ⟨⟨d,x⟩,y⟩ ⟨⟨e,u⟩,v⟩ h
  simp only [extend,Prod.mk.injEq] at h
  obtain ⟨⟨rfl,h⟩,rfl⟩ := h
  rw [add_left_cancel h]

private def nextLaw (r : D → Point G) (y : Point G) (z : D × G) : Point G :=
  (r z.1).side y z.2

private lemma tree_step (a : Point D) (r : D → Point G) (y : Point G) :
    (tree (tree a (fun d => (r d).plus y)) (nextLaw r y)).p =
      push extend (independent (tree a r).p y.p) := by
  funext z
  rcases z with ⟨⟨d,t⟩,x⟩
  have e (b : (D × G) × G) : extend b = ((d,t),x) ↔ b = ((d,x),x+t) := by
    constructor
    · intro hb
      apply extend_inj
      rw [hb]
      simp [extend]
    · rintro rfl
      simp [extend]
  simp only [push,e,Fintype.sum_ite_eq',independent,tree,nextLaw,joint,mul_assoc,Point.side_weight]

private def shift (u : G) (z : D × G) : D × G := (z.1,z.2+u)

omit [Fintype D] [DecidableEq D] [Fintype G] [DecidableEq G] in
private lemma shift_extend (u : G) :
    shift (D := D × G) u ∘ extend =
      extend ∘ Prod.map (shift (D := D) u) (fun x => x+u) := by
  funext z
  simp only [Function.comp_apply,shift,extend,Prod.map_fst,Prod.map_snd]
  rw [add_add_add_comm,twice_zero,add_zero]

/-- Translation of all trials by a common offset leaves their differences
fixed. The entropy of the translated list grows by at most the entropy of
its last entry. -/
private lemma shifted_step (w : Point G) (b : G → Point (D × G)) (Y : G → Point G)
    (s : G → G) :
    H (mixture w.p (fun i => push (shift (s i))
      (push extend (independent (b i).p (Y i).p)))) ≤
    H (mixture w.p (fun i => push (shift (s i)) (b i).p)) +
    H (mixture w.p (fun i => push (fun x => x+s i) (Y i).p)) := by
  let c i := independent (b i).p (Y i).p
  let f i := Prod.map (shift (D := D) (s i)) (fun x => x+s i)
  let p := mixture w.p (fun i => push (f i) (c i))
  have hc (i) := independent_couples (b i).law (Y i).law
  have hp : Law p := w.law.mix (fun i => (hc i).law.pushforward (f i))
  have he : mixture w.p (fun i => push (shift (s i))
      (push extend (independent (b i).p (Y i).p))) = push extend p := by
    simp only [p,c,f,push_mixture,push_comp,shift_extend]
  have hl i : push Prod.fst (push (f i) (c i)) = push (shift (s i)) (b i).p := by
    rw [push_comp]
    change push (shift (s i) ∘ Prod.fst) (c i) = _
    unfold c
    rw [← push_comp,(hc i).left]
  have hr i : push Prod.snd (push (f i) (c i)) = push (fun x => x+s i) (Y i).p := by
    rw [push_comp]
    change push ((fun x => x+s i) ∘ Prod.snd) (c i) = _
    unfold c
    rw [← push_comp,(hc i).right]
  rw [he,H_push_inj _ extend_inj]
  have h := H_subadd hp
  unfold p at h
  simp only [push_mixture,hl,hr] at h
  exact h

/-- A common finite index type for the observed differences, with the
corresponding posterior law, conditional entropy and translated-list bound.
The induction adds a single fresh draw, so there is no dyadic restriction. -/
private lemma realize (w : Point G) (Y : G → Point G) (n : ℕ) (hn : 0 < n) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D)
        (a : G → Point D) (r : G → D → Point G),
      (∀ i f, (batch (Family.pure (Y i)) n).avg f =
        ∑ d, (a i).p d * f (r i d)) ∧
      (∀ i, H (tree (a i) (r i)).p = (n:ℝ) * (Y i).ent) ∧
      (∀ s : G → G, H (mixture w.p (fun i => push (shift (s i)) (tree (a i) (r i)).p)) ≤
        (n:ℝ) * H (mixture w.p (fun i => push (fun x => x+s i) (Y i).p))) := by
  induction n, hn using Nat.le_induction with
  | base =>
    let a : Point Unit := ⟨fun _ => 1, by constructor <;> simp⟩
    let j : G → Unit × G := fun x => ((),x)
    have hj : Function.Injective j := fun _ _ e => congrArg Prod.snd e
    have e i : (tree a (fun _ => Y i)).p = push j (Y i).p := by
      funext z
      rcases z with ⟨⟨⟩,x⟩
      simp [tree,a,joint,push,j]
    refine ⟨Unit,inferInstance,inferInstance,fun _ => a,fun i _ => Y i,?_,?_,?_⟩
    · intro i f
      simp [a,batch]
    · intro i
      rw [e,H_push_inj _ hj,Nat.cast_one,one_mul]
      rfl
    · intro s
      have hs : mixture w.p (fun i => push (shift (s i)) (tree a (fun _ => Y i)).p) =
          push j (mixture w.p (fun i => push (fun x => x+s i) (Y i).p)) := by
        simp only [e,push_mixture,push_comp]
        rfl
      rw [hs,H_push_inj _ hj,Nat.cast_one,one_mul]
  | succ n hn ih =>
    obtain ⟨D,fin,dec,a,r,ha,he,hs⟩ := ih
    refine ⟨D × G,inferInstance,inferInstance,fun i => tree (a i) (fun d => (r i d).plus (Y i)),
      fun i => nextLaw (r i) (Y i),?_,?_,?_⟩
    · intro i f
      rw [batch_add _ hn (by decide : 0 < 1)]
      simp only [meet,avg_bind,batch,avg_pure,ha,Point.sides,Point.avg_label,
        tree,joint,nextLaw,Fintype.sum_prod_type,mul_sum,mul_assoc]
    · intro i
      rw [tree_step,H_push_inj _ extend_inj,
        H_independent _ _ (tree (a i) (r i)).law (Y i).law,he,Nat.cast_add,Nat.cast_one,
        add_mul,one_mul]
      rfl
    · intro s
      simp only [tree_step,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (shifted_step w (fun i => tree (a i) (r i)) Y s).trans (add_le_add (hs s) le_rfl)

omit [AddCommGroup G] [Module (ZMod 2) G] in
private lemma submod {p : D × G × G → ℝ} (hp : Law p) :
    H (push Prod.fst p) + H p ≤
      H (push (fun a => (a.1,a.2.1)) p) + H (push (fun a => (a.1,a.2.2)) p) := by
  obtain ⟨r,hr,he⟩ := disintegrate hp
  have hb := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (H_subadd (hr i)) ((hp.pushforward Prod.fst).1 i))
  simp only [mul_add, sum_add_distrib] at hb
  have ha := H_joint (push Prod.fst p) hr
  have hu := trial_chain (push Prod.fst p) hr Prod.fst
  have hv := trial_chain (push Prod.fst p) hr Prod.snd
  rw [he] at ha hu hv
  rw [ha,hu,hv]
  linarith only [hb]

omit [Module (ZMod 2) G] in
/-- The two lists share the same differences. Together they determine
the common offset, as well as the unshifted list. -/
private lemma common_entropy (w : Point G) (a : G → Point D) (r : G → D → Point G) :
    (∑ i, w.p i * H (a i).p) + (H w.p + ∑ i, w.p i * H (tree (a i) (r i)).p) ≤
    H (mixture w.p (fun i => push (shift 0) (tree (a i) (r i)).p)) +
    H (mixture w.p (fun i => push (shift i) (tree (a i) (r i)).p)) := by
  let b i := tree (a i) (r i)
  let p := joint w.p (fun i => (b i).p)
  have hp : Law p := w.law.jointLaw fun i => (b i).law
  let f (z : G × D × G) := (z.2.1,z.2.2,z.2.2+z.1)
  have hf : Function.Injective f := by
    rintro ⟨i,d,x⟩ ⟨j,e,y⟩ h
    simp only [f,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,h⟩ := h
    rw [add_left_cancel h]
  have h := submod (hp.pushforward f)
  rw [push_comp,H_push_inj _ hf,push_comp,push_comp] at h
  change H (push (fun z => z.2.1) p) + H p ≤
    H (push (fun z => z.2) p) + H (push (fun z => shift z.1 z.2) p) at h
  have marginal i : push Prod.fst (b i).p = (a i).p :=
    push_joint_left _ (fun d => (r i d).law)
  have hd : push (fun z => z.2.1) p = mixture w.p (fun i => (a i).p) := by
    unfold p
    rw [push_joint]
    change mixture w.p (fun i => push Prod.fst (b i).p) = _
    simp only [marginal]
  have he : H p = H w.p + ∑ i, w.p i * H (b i).p := H_joint _ (fun i => (b i).law)
  rw [hd,he] at h
  have he0 : shift (G := G) (D := D) 0 = id := by
    funext z
    simp [shift]
  unfold p at h
  rw [push_joint_right,push_joint] at h
  simp only [he0,push_id']
  exact (add_le_add (H_mixture w.law fun i => (a i).law) le_rfl).trans h

end Repeated
open Repeated

/-- Draw an offset with law w. Conditional on this offset i, draw t
independent representatives from Y i. The laws of one representative
and of its translate by i are u and v respectively. -/
theorem many_trial (S : Flat G) (w : Point G) (Y : G → Point G) (u v : Point G)
    (hu : mixture w.p (fun i => (Y i).p) = u.p)
    (hv : mixture w.p (fun i => push (fun x => x+i) (Y i).p) = v.p)
    {t : ℕ} (ht : 0 < t) :
    (t:ℝ)*loss S u + (t:ℝ)*loss S v ≤
      loss S w + ∑ i, w.p i * ((t:ℝ)*loss S (Y i) + obs S (Family.pure (Y i)) t) := by
  obtain ⟨D,fin,dec,a,r,ha,he,hs⟩ := realize w Y t ht
  have h₁ := hs (fun _ => 0)
  have h₂ := hs id
  have ez i : push (fun x => x+(0:G)) (Y i).p = (Y i).p := by
    rw [show (fun x : G => x+0) = id by funext x; simp,push_id']
  simp only [ez,hu] at h₁
  simp only [id_eq,hv] at h₂
  have main := (common_entropy w a r).trans (add_le_add h₁ h₂)
  have cost (i : G) : (t:ℝ)*loss S (Y i) + obs S (Family.pure (Y i)) t =
      (2*(t:ℝ)-1)*cap S - (H (a i).p + H (tree (a i) (r i)).p) := by
    have hj : H (tree (a i) (r i)).p =
        H (a i).p + ∑ d, (a i).p d * (r i d).ent := H_joint _ (fun d => (r i d).law)
    have hb : h S (batch (Family.pure (Y i)) t) =
        cap S - ∑ d, (a i).p d * (r i d).ent := by
      unfold h loss
      rw [avg_sub,avg_const,ha]
    rw [obs,hb,h,avg_pure]
    unfold loss
    linarith only [hj,he i]
  simp only [cost,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,w.law.2,one_mul]
  unfold loss Point.ent
  linarith only [main]

private lemma many_point (S : Flat G) (p q r : Point G) {t : ℕ} (ht : 0 < t) :
    (t:ℝ)*loss S (p.plus q) + (t:ℝ)*loss S (p.plus r) ≤
      loss S (q.plus r) + (q.sides r).avg
        (fun u => (t:ℝ)*loss S (p.plus u) + obs S (Family.pure (p.plus u)) t) :=
  many_trial S (q.plus r) (fun i => p.plus (q.side r i))
    (p.plus q) (p.plus r) (trial3_left _ _ _) (trial3_right _ _ _) ht

/-- The many-trial curvature inequality. Each conditional trial uses the
same retained labels, and the outer average resamples the labels. -/
theorem many_trial3 (S : Flat G) (P Q : LawFam G) {t : ℕ} (ht : 0 < t) :
    (1 - 1/(t:ℝ))*h S (addLaw Q Q) ≤
      (h S (addLaw Q Q)+h S (addLaw P (meet Q Q))-2*h S (addLaw P Q)) +
      (addLaw P (meet Q Q)).avg (fun k => obs S (Family.pure k) t) / (t:ℝ) := by
  let lhs (p q r : Point G) := (t:ℝ)*loss S (p.plus q) + (t:ℝ)*loss S (p.plus r)
  let rhs (p q r : Point G) := loss S (q.plus r) + (q.sides r).avg
      (fun u => (t:ℝ)*loss S (p.plus u) + obs S (Family.pure (p.plus u)) t)
  have est :
      (P.avg fun p => Q.avg fun q => Q.avg (lhs p q)) ≤
        (P.avg fun p => Q.avg fun q => Q.avg (rhs p q)) :=
    P.avg_le fun i _ => Q.avg_le fun j _ => Q.avg_le fun k _ => many_point _ _ _ _ ht
  simp only [lhs,rhs,avg_add,avg_mul,avg_const] at est
  have hpos : 0 < (t:ℝ) := by exact_mod_cast ht
  rw [← sub_le_iff_le_add',le_div_iff₀ hpos,sub_mul,mul_right_comm (1-1/(t:ℝ)),
    sub_mul,div_mul_cancel₀ _ hpos.ne']
  simp only [h,addLaw,meet,avg_bind,avg_map]
  linarith only [est]

#print axioms many_trial
#print axioms many_trial3
end Dense50

