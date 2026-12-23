module
public import Dense50.Sums
/-! Restriction to parallel fibres keeps the original ambient space.
We track their common direction separately as a subspace S. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]


abbrev Flat (G : Type) [AddCommGroup G] [Module (ZMod 2) G] := Submodule (ZMod 2) G

namespace Point
def within (S : Flat G) (p : Point G) : Prop :=
  ∀ x y, 0 < p.p x → 0 < p.p y → x-y ∈ S

def atClass (p : Point G) (S : Flat G) (c : G ⧸ S) : Point G :=
  normalized p (fun x => if (Submodule.Quotient.mk x : G ⧸ S) = c then p.p x else 0)
    (fun x => ite_nonneg (p.law.1 x) le_rfl)

def proj (p : Point G) (S : Flat G) : Point (G ⧸ S) :=
  p.image Submodule.Quotient.mk

def fibers (p : Point G) (S : Flat G) : LawFam G :=
  (p.proj S).label (p.atClass S)

omit [DecidableEq G] in
lemma class_weight (p : Point G) (S : Flat G) (c : G ⧸ S) (x : G) :
    (p.proj S).p c * (p.atClass S c).p x =
    if (Submodule.Quotient.mk x : G ⧸ S) = c then p.p x else 0 := by
  exact normalize_mass p (fun a => if (Submodule.Quotient.mk a : G ⧸ S) = c then p.p a else 0)
    _ x

lemma side_within {p q : Point G} {S : Flat G} (a : p.within S) :
    (p.sides q).Forall (within S) := by
  intro t ht x y hx hy
  have h (z) (hz : 0 < (p.side q t).p z) : 0 < p.p z := by
    have l := mul_pos (show 0 < (p.plus q).p t from ht) hz
    rw [side_weight p q t z] at l
    exact pos_of_mul_pos_left l (q.law.1 _)
  exact a x y (h x hx) (h y hy)

omit [DecidableEq G] in
lemma class_mem {p : Point G} {S : Flat G} {c : G ⧸ S} {x : G}
    (hc : 0 < (p.proj S).p c) (hx : 0 < (p.atClass S c).p x) :
    (Submodule.Quotient.mk x : G ⧸ S) = c ∧ 0 < p.p x := by
  have k := mul_pos hc hx
  rw [class_weight] at k
  split at k
  · exact ⟨by assumption,k⟩
  · exact (lt_irrefl _ k).elim

omit [DecidableEq G] in
lemma fibers_within (p : Point G) (S : Flat G) :
    (p.fibers S).Forall (within S) := by
  intro c hc x y hx hy
  exact (Submodule.Quotient.eq S).mp
    ((class_mem (p := p) (S := S) (c := c) hc hx).1.trans
    (class_mem (p := p) (S := S) (c := c) hc hy).1.symm)

omit [Module (ZMod 2) G] in
lemma repr {p q : Point G} {t : G} (h : 0 < (p.plus q).p t) :
    ∃ a b, t=a+b ∧ 0 < p.p a ∧ 0 < q.p b := by
  obtain ⟨z,hz,e⟩ := (push_pos_iff (p.pair q).law
    (fun z : G × G => z.1+z.2) t).mp h
  exact ⟨z.1,z.2,e.symm,pos_of_mul_pos_left hz (q.law.1 _),pos_of_mul_pos_right hz (p.law.1 _)⟩

lemma plus_within {p q : Point G} {S : Flat G} (a : p.within S) (b : q.within S) :
    (p.plus q).within S := by
  intro x y hx hy
  obtain ⟨i,j,rfl,hi,hj⟩ := repr hx
  obtain ⟨k,l,rfl,hk,hl⟩ := repr hy
  rw [add_sub_add_comm]
  exact S.add_mem (a _ _ hi hk) (b _ _ hj hl)

end Point

open Family

def Fits (P : LawFam G) (S : Flat G) := P.Forall (Point.within S)

def addLaw (P Q : LawFam G) : LawFam G :=
  P.bind fun p => Q.map p.plus

def meet (P Q : LawFam G) : LawFam G :=
  P.bind fun p => Q.bind p.sides

def cut (P : LawFam G) (S : Flat G) : LawFam G := P.bind (·.fibers S)

theorem fits_sum {P Q : LawFam G} {S : Flat G} (a : Fits P S) (b : Fits Q S) :
    Fits (addLaw P Q) S :=
  on_bind (fun i hi => on_map (fun j hj => Point.plus_within (a i hi) (b j hj)))

theorem fits_meet {P Q : LawFam G} {S : Flat G} (a : Fits P S) :
    Fits (meet P Q) S :=
  on_bind (fun i hi => on_bind (fun _ _ => Point.side_within (a i hi)))

omit [DecidableEq G] in
theorem fits_cut (P : LawFam G) (S : Flat G) : Fits (cut P S) S :=
  on_bind (fun _ _ => Point.fibers_within _ _)

def cap (S : Flat G) := Real.log (Fintype.card S)
def loss (S : Flat G) (p : Point G) := cap S - p.ent
def h (S : Flat G) (P : LawFam G) := P.avg (loss S)
def tax (S T : Flat G) := cap S - cap T
def profile (S : Flat G) (P : LawFam G) (T : Flat G) :=
  tax S T - P.avg (fun p => (p.proj T).ent)
def Spread (S : Flat G) (P : LawFam G) (l : ℝ) :=
  ∀ T, T ≤ S → profile S P T ≤ l * tax S T
