module
public import Dense50.Many
import all Dense50.Many
import all Dense50.TrialLifts

/-! Conditional trials with a fresh independent retained label on every draw. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Sharp.FB Finset
open scoped Classical
namespace Dense50
open Family Repeated

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fresh
variable {D : Type} [Fintype D] [DecidableEq D]

/-- Append the new label and the difference from the representative. -/
private def appendDraw (z : (D × G) × (I × G)) : ((D × I) × G) × G :=
  (((z.1.1,z.2.1),z.1.2+z.2.2),z.1.2)

omit [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    [Fintype G] [DecidableEq G] [Module (ZMod 2) G] in
private lemma append_inj : Function.Injective (appendDraw (G := G) (D := D) (I := I)) := by
  rintro ⟨⟨d,x⟩,j,y⟩ ⟨⟨e,u⟩,k,v⟩ h
  simp only [appendDraw,Prod.mk.injEq] at h
  obtain ⟨⟨⟨rfl,rfl⟩,h⟩,rfl⟩ := h
  rw [add_left_cancel h]

private def posterior (r : D → Point G) (y : I → Point G) (z : (D × I) × G) : Point G :=
  (r z.1.1).side (y z.1.2) z.2

private lemma append_law (a : Point D) (r : D → Point G) (L : Point I) (y : I → Point G) :
    (tree (tree (a.pair L) (fun d => (r d.1).plus (y d.2))) (posterior r y)).p =
      push appendDraw (independent (tree a r).p (tree L y).p) := by
  funext z
  rcases z with ⟨⟨⟨d,j⟩,t⟩,x⟩
  have e (b : (D × G) × (I × G)) :
      appendDraw b = (((d,j),t),x) ↔ b = ((d,x),j,x+t) := by
    constructor
    · intro hb
      apply append_inj
      rw [hb]
      simp [appendDraw]
    · rintro rfl
      simp [appendDraw]
  simp only [push,e,Fintype.sum_ite_eq',Point.pair,independent,tree,posterior,joint,mul_assoc,
    Point.side_weight]
  ring

omit [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] in
private lemma shift_append (u : G) :
    shift (D := (D × I) × G) u ∘ appendDraw =
      appendDraw ∘ Prod.map (shift (D := D) u) (shift (D := I) u) := by
  funext z
  simp only [Function.comp_apply,shift,appendDraw,Prod.map_fst,Prod.map_snd]
  rw [add_add_add_comm,twice_zero,add_zero]

private lemma shifted_append (w : Point G) (b : G → Point (D × G)) (Y : G → Point (I × G))
    (s : G → G) :
    H (mixture w.p (fun i => push (shift (s i))
      (push appendDraw (independent (b i).p (Y i).p)))) ≤
    H (mixture w.p (fun i => push (shift (s i)) (b i).p)) +
    H (mixture w.p (fun i => push (shift (D := I) (s i)) (Y i).p)) := by
  let c i := independent (b i).p (Y i).p
  let f i := Prod.map (shift (D := D) (s i)) (shift (D := I) (s i))
  let p := mixture w.p (fun i => push (f i) (c i))
  have hc (i) := independent_couples (b i).law (Y i).law
  have hp : Law p := w.law.mix (fun i => (hc i).law.pushforward (f i))
  have he : mixture w.p (fun i => push (shift (s i))
      (push appendDraw (independent (b i).p (Y i).p))) = push appendDraw p := by
    simp only [p,c,f,push_mixture,push_comp,shift_append]
  have hl i : push Prod.fst (push (f i) (c i)) = push (shift (s i)) (b i).p := by
    rw [push_comp]
    change push (shift (s i) ∘ Prod.fst) (c i) = _
    unfold c
    rw [← push_comp,(hc i).left]
  have hr i : push Prod.snd (push (f i) (c i)) = push (shift (D := I) (s i)) (Y i).p := by
    rw [push_comp]
    change push ((shift (D := I) (s i)) ∘ Prod.snd) (c i) = _
    unfold c
    rw [← push_comp,(hc i).right]
  rw [he,H_push_inj _ append_inj]
  have h := H_subadd hp
  unfold p at h
  simp only [push_mixture,hl,hr] at h
  exact h

/-- The common alphabet D records both the full list of independent
labels and the differences. The entropy of one retained label is included
on both sides of the translated-list bound. -/
private lemma realize_labels (w : Point G) (L : Point I) (Y : G → I → Point G)
    (n : ℕ) (hn : 0 < n) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D)
        (a : G → Point D) (r : G → D → Point G),
      (∀ i f, (batch (L.label (Y i)) n).avg f = ∑ d, (a i).p d * f (r i d)) ∧
      (∀ i, H (tree (a i) (r i)).p = (n:ℝ) * H (tree L (Y i)).p) ∧
      (∀ s : G → G, H (mixture w.p (fun i => push (shift (s i)) (tree (a i) (r i)).p)) ≤
        (n:ℝ) * H (mixture w.p (fun i => push (shift (s i)) (tree L (Y i)).p))) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨I,inferInstance,inferInstance,fun _ => L,Y,?_,?_,?_⟩
    · intro i f
      rfl
    · intro i
      rw [Nat.cast_one,one_mul]
    · intro s
      rw [Nat.cast_one,one_mul]
  | succ n hn ih =>
    obtain ⟨D,fin,dec,a,r,ha,he,hs⟩ := ih
    refine ⟨(D × I) × G,inferInstance,inferInstance,
      fun i => tree ((a i).pair L) (fun d => (r i d.1).plus (Y i d.2)),
      fun i => posterior (r i) (Y i),?_,?_,?_⟩
    · intro i f
      rw [batch_add _ hn (by decide : 0 < 1)]
      simp only [meet,avg_bind,batch,ha,Point.sides,Point.avg_label,tree,joint,posterior,
        Point.pair,independent,Fintype.sum_prod_type,mul_sum,mul_assoc]
    · intro i
      rw [append_law,H_push_inj _ append_inj,
        H_independent _ _ (tree (a i) (r i)).law (tree L (Y i)).law,he,
        Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    · intro s
      simp only [append_law,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (shifted_append w (fun i => tree (a i) (r i)) (fun i => tree L (Y i)) s).trans
        (add_le_add (hs s) le_rfl)

omit [Module (ZMod 2) G] in
private lemma labelled_mixture (w : Point G) (L : Point I) (Y : G → I → Point G)
    (u : I → Point G) (s : G → G)
    (hu : ∀ j, mixture w.p (fun i => push (fun x => x+s i) (Y i j).p) = (u j).p) :
    mixture w.p (fun i => push (shift (s i)) (tree L (Y i)).p) = (tree L u).p := by
  funext z
  rcases z with ⟨j,x⟩
  have hs i : push (shift (s i)) (tree L (Y i)).p (j,x) =
      L.p j * push (fun x => x+s i) (Y i j).p x := by
    simp only [push,tree,joint,shift,Prod.mk.injEq,ite_and,Fintype.sum_prod_type_right,
      Fintype.sum_ite_eq',mul_sum,mul_ite,mul_zero]
  change (∑ i, w.p i * push (shift (s i)) (tree L (Y i)).p (j,x)) = L.p j * (u j).p x
  rw [← hu]
  simp only [hs,mixture,mul_sum,mul_left_comm (w.p _) (L.p j)]

omit [DecidableEq I] [DecidableEq G] in
private lemma label_loss (S : Flat G) (L : Point I) (u : I → Point G) :
    h S (L.label u) = cap S + H L.p - H (tree L u).p := by
  have e : H (tree L u).p = H L.p + ∑ j, L.p j * (u j).ent :=
    H_joint _ (fun j => (u j).law)
  unfold h loss
  rw [avg_sub,avg_const,Point.avg_label,e]
  ring

end Fresh
open Fresh

/-- Draw an offset i once. At each trial resample the independent
retained label j with law L and then the representative with law Y i j.
The observations use the entire labelled family at the fixed offset i. -/
theorem fresh_trial (S : Flat G) (w : Point G) (L : Point I) (Y : G → I → Point G)
    (u v : I → Point G)
    (hu : ∀ j, mixture w.p (fun i => (Y i j).p) = (u j).p)
    (hv : ∀ j, mixture w.p (fun i => push (fun x => x+i) (Y i j).p) = (v j).p)
    {t : ℕ} (ht : 0 < t) :
    (t:ℝ)*h S (L.label u) + (t:ℝ)*h S (L.label v) ≤
      loss S w + ∑ i, w.p i * ((t:ℝ)*h S (L.label (Y i)) + obs S (L.label (Y i)) t) := by
  obtain ⟨D,fin,dec,a,r,ha,he,hs⟩ := realize_labels w L Y t ht
  have h₁ := hs (fun _ => 0)
  have h₂ := hs id
  have e₁ := labelled_mixture w L Y u (fun _ => 0) (by
    intro j
    rw [show (fun x : G => x+0) = id by funext x; simp]
    simp only [push_id',hu])
  rw [e₁] at h₁
  rw [labelled_mixture w L Y v id hv] at h₂
  have main := (common_entropy w a r).trans (add_le_add h₁ h₂)
  have cost (i : G) : (t:ℝ)*h S (L.label (Y i)) + obs S (L.label (Y i)) t =
      ((2*(t:ℝ)-1)*cap S + 2*(t:ℝ)*H L.p) - (H (a i).p + H (tree (a i) (r i)).p) := by
    have hj : H (tree (a i) (r i)).p =
        H (a i).p + ∑ d, (a i).p d * (r i d).ent := H_joint _ (fun d => (r i d).law)
    have hb : h S (batch (L.label (Y i)) t) =
        cap S - ∑ d, (a i).p d * (r i d).ent := by
      unfold h loss
      rw [avg_sub,avg_const,ha]
    rw [obs,hb,label_loss]
    linarith only [hj,he i]
  simp only [cost,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,w.law.2,one_mul]
  rw [label_loss,label_loss]
  unfold loss Point.ent
  linarith only [main]

private lemma fresh_point (S : Flat G) (P : LawFam G) (q r : Point G)
    {t : ℕ} (ht : 0 < t) :
    (t:ℝ)*h S (addLaw P (Family.pure q)) + (t:ℝ)*h S (addLaw P (Family.pure r)) ≤
      loss S (q.plus r) + (q.sides r).avg
        (fun y => (t:ℝ)*h S (addLaw P (Family.pure y)) + obs S (addLaw P (Family.pure y)) t) := by
  let L : Point (Σ _ : P.I, Unit) :=
    ⟨(addLaw P (Family.pure q)).p,(addLaw P (Family.pure q)).law⟩
  let k (y : Point G) (j : Σ _ : P.I, Unit) := (P.val j.1).plus y
  exact fresh_trial S (q.plus r) L (fun i => k (q.side r i)) (k q) (k r)
    (fun j => trial3_left _ _ _) (fun j => trial3_right _ _ _) ht

/-- Conditional curvature with fresh P labels. Only the two Q labels
and their sum are shared across all t trials. -/
theorem fresh_many_trial3 (S : Flat G) (P Q : LawFam G) {t : ℕ} (ht : 0 < t) :
    (1 - 1/(t:ℝ))*h S (addLaw Q Q) ≤
      (h S (addLaw Q Q)+h S (addLaw P (meet Q Q))-2*h S (addLaw P Q)) +
      (meet Q Q).avg (fun r => obs S (addLaw P (Family.pure r)) t) / (t:ℝ) := by
  let lhs (q r : Point G) := (t:ℝ)*h S (addLaw P (Family.pure q)) +
      (t:ℝ)*h S (addLaw P (Family.pure r))
  let rhs (q r : Point G) := loss S (q.plus r) + (q.sides r).avg
      (fun y => (t:ℝ)*h S (addLaw P (Family.pure y)) + obs S (addLaw P (Family.pure y)) t)
  have est : (Q.avg fun q => Q.avg (lhs q)) ≤ (Q.avg fun q => Q.avg (rhs q)) :=
    Q.avg_le fun j _ => Q.avg_le fun k _ => fresh_point _ _ _ _ ht
  simp only [lhs,rhs,avg_add,avg_mul,avg_const] at est
  have eh (B : LawFam G) :
      (B.avg fun y => h S (addLaw P (Family.pure y))) = h S (addLaw P B) := by
    simp only [h,addLaw,avg_bind,avg_map,avg_pure]
    exact exchange B P (fun y x => loss S (x.plus y))
  have hqq : h S (addLaw Q Q) = Q.avg fun q => Q.avg fun r => loss S (q.plus r) := by
    simp only [h,addLaw,avg_bind,avg_map]
  have hpos : 0 < (t:ℝ) := by exact_mod_cast ht
  rw [← sub_le_iff_le_add',le_div_iff₀ hpos,sub_mul,mul_right_comm (1-1/(t:ℝ)),
    sub_mul,div_mul_cancel₀ _ hpos.ne',hqq,← eh Q,← eh (meet Q Q)]
  simp only [meet,avg_bind]
  linarith only [est]

#print axioms fresh_trial
#print axioms fresh_many_trial3
end Dense50

