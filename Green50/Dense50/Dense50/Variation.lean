module
public import Dense50.Profile
public import FBTransferPinsker
/-! Entropy deficiency on cosets controls event probabilities under translation.
Total variation is stated through all Boolean tests. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

open Family

def uni (X : Type) [Fintype X] [Nonempty X] : Point X where
  p := fun _ => (Fintype.card X : ℝ)⁻¹
  law := by
    refine ⟨fun _ => by positivity,?_⟩
    simp only [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)

theorem ent_uni (X : Type) [Fintype X] [Nonempty X] :
    (uni X).ent = log (Fintype.card X) := by
  rw [Point.ent,H_log]
  have e (x : X) : -log ((uni X).p x) = log (Fintype.card X) := by simp [uni]
  simp only [e,← sum_mul,(uni X).law.2,one_mul]

theorem event_uni {X : Type} [Fintype X] [Nonempty X] (p : Point X) (E : X → Bool) :
    (event (uni X).p E - event p.p E)^2 ≤ log (Fintype.card X) - p.ent := by
  have a := event_pinsker p.law (uni X).law
    (fun _ _ => show (0:ℝ) < (Fintype.card X : ℝ)⁻¹ by positivity) E
  have e (x : X) : -log ((uni X).p x) = log (Fintype.card X) := by simp [uni]
  simp only [e,← sum_mul,p.law.2,one_mul] at a
  exact a

def swing {G : Type} [Fintype G] [Add G] (p : Point G) (v : G) (E : G → Bool) :=
  event p.p (fun x => E (v+x)) - event p.p E

theorem event_coset {S : Flat G} {p : Point G} (h : p.within S)
    {v : G} (hv : v ∈ S) (E : G → Bool) :
    swing p v E ^ 2 ≤ 4*loss S p := by
  obtain ⟨a, ha⟩ := p.law.positive_point
  let f : G → S := fun y => if h : y-a ∈ S then ⟨y-a,h⟩ else 0
  have key (z : G) (hz : 0 < p.p z) : (f z).val = z-a := by
    simp [f,h z a hz ha]
  let r := p.image f
  have b : p.ent ≤ r.ent := by
    have m : H (push id p.p) ≤ H (push f p.p) := by
      apply H_coarsen p.law
      intro y z hy hz e
      have j := congrArg Subtype.val e
      rw [key y hy, key z hz] at j
      exact sub_left_inj.mp j
    rwa [push_id'] at m
  let q := uni S
  let w : S := ⟨v,hv⟩
  let A : S → Bool := fun z => E (z.val+a)
  have eq (D : G → Bool) :
      event r.p (fun z => D (z.val+a)) = event p.p D := by
    change event (push f p.p) _ = _
    rw [event_push,event_eq]
    apply sum_congr rfl
    intro x _
    rcases (p.law.1 x).eq_or_lt with e|e
    · simp [← e]
    · rw [key x e,sub_add_cancel]
  have flip : event q.p (fun z => A (w+z)) = event q.p A := by
    rw [event_eq,event_eq]
    exact Point.sum_flip (fun t : S => q.p t * (if A t then 1 else 0)) w
  have g : event r.p (fun z => A (w+z)) = event p.p (fun z => E (v+z)) := by
    simpa only [A,Submodule.coe_add,add_assoc] using eq (fun x => E (v+x))
  have i := event_uni r A
  have j := event_uni r (fun z => A (w+z))
  change (event q.p (fun z => A (w+z)) - _) ^ 2 ≤ cap S - r.ent at j
  change (event q.p A - event r.p A)^2 ≤ cap S - r.ent at i
  rw [flip,g] at j
  rw [show event r.p A = event p.p E from eq E] at i
  unfold swing loss
  linarith only [i,j,b,sq_nonneg (2*event q.p A - event p.p E - event p.p (fun x => E (v+x)))]

omit [AddCommGroup G] [DecidableEq G] [Module (ZMod 2) G] in
lemma avg_sq (P : LawFam G) (f : Point G → ℝ) : (P.avg f)^2 ≤ P.avg (fun p => (f p)^2) := by
  have s : P.avg (fun p => 2*P.avg f*f p) ≤ P.avg (fun p => (f p)^2+(P.avg f)^2) :=
    P.avg_le fun i _ => by linarith only [sq_nonneg (f (P.val i)-P.avg f)]
  rw [avg_mul,avg_add,avg_const] at s
  linarith only [s]

theorem event_fits {P : LawFam G} {S : Flat G} (hp : Fits P S)
    {v : G} (hv : v ∈ S) (E : G → Bool) :
    (P.avg (fun p => swing p v E))^2 ≤ 4*h S P := by
  rw [h,←avg_mul]
  exact (avg_sq _ _).trans (P.avg_le fun i hi => event_coset (hp i hi) hv E)

#print axioms event_fits
end Dense50
