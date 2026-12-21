import Cold.Orbit

namespace Cold

/-- An edge out of i is indexed by the digit e. The value 2*j+2+b
records destination j and primary digit b. Zero is no edge. -/
structure Machine where
  n : Nat
  go : Nat → Nat → Nat

def tab (n data : Nat) : Machine :=
  ⟨n, fun i e => field 16 data (2*i+e)⟩

def run (g : Machine) (b e : Nat → Nat) : Prop :=
  ∃ s : Nat → Nat, ∃ N, ∀ i, N ≤ i →
    s i < g.n ∧ e i < 2 ∧ b i < 2 ∧ g.go (s i) (e i) = 2*s (i+1)+2+b i

def initial : Machine := ⟨7, fun i e =>
  let v := 2*(i+4)+e
  if v%11 < 4 then 0 else 2*(v%11-4)+2+v/11⟩

def extend (g : Machine) (q : Nat) : Machine :=
  ⟨g.n*2*(q-4),fun a e =>
    let flag := a/(q-4)%2
    let prev := g.go (a/(q-4)/2) e
    let z := (2*(a%(q-4)+4) + (if flag=0 then prev%2 else e))%q
    if prev<2 ∨ z<4 then 0 else 2*((2*(prev/2-1)+flag)*(q-4)+(z-4))+2+prev%2⟩

def Avoid (q : Nat) (b : Nat → Nat) : Prop :=
  ∃ z : Nat → Nat, ∀ i, 4 ≤ z i ∧ z i < q ∧ z (i+1) = (2*z i+b i)%q

theorem extend_run {g : Machine} {b e : Nat → Nat} {q : Nat}
    (hq : 4 < q) (r : run g b e) (avoid : Avoid q b ∨ Avoid q e) :
    run (extend g q) b e := by
  obtain ⟨s,N,h⟩ := r
  have ex : ∃ f, f < 2 ∧ Avoid q (if f = 0 then b else e) := by
    rcases avoid with x|y
    · exact ⟨0,by decide,x⟩
    · exact ⟨1,by decide,y⟩
  obtain ⟨f,hf,z,hz⟩ := ex
  let a := fun i => (2*s i+f)*(q-4)+(z i-4)
  refine ⟨a,N,?_⟩
  intro i hi
  obtain ⟨si,ei,bi,st⟩ := h i hi
  obtain ⟨lo,up,t⟩ := hz i
  have v : z i-4 < q-4 := by omega
  have qa : a i / (q-4) = 2*s i+f := by
    unfold a
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt v,Nat.zero_add]
  have ra : a i % (q-4) = z i-4 := by
    unfold a
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt v]
  refine ⟨(Nat.div_lt_iff_lt_mul (by omega : 0 < q-4)).mp (by rw [qa];omega),ei,bi,?_⟩
  change (let flag := a i/(q-4)%2
          let prev := g.go (a i/(q-4)/2) (e i)
          let w := (2*(a i%(q-4)+4) + (if flag = 0 then prev%2 else e i))%q
          if prev<2 ∨ w<4 then 0 else 2*((2*(prev/2-1)+flag)*(q-4)+(w-4))+2+prev%2) = _
  dsimp only
  rw [qa,ra,show (2*s i+f)%2=f by omega, show (2*s i+f)/2=s i by omega,st,
      show (2*s (i+1)+2+b i)%2=b i by omega,show (2*s (i+1)+2+b i)/2-1=s (i+1) by omega,
      Nat.sub_add_cancel lo,show (if f=0 then b i else e i) =
        (if f=0 then b else e) i by split <;> rfl,←t]
  have := (hz (i+1)).1
  rw [ite_eq_right (by omega)]

/-- A nonincreasing rank on transitions. Ties must project to a valid
transition of the next machine. This allows pruning before the next extension. -/
def reduceAt (g h : Machine) (w i e : Nat) : Bool :=
  let y := g.go i e
  let a := field 32 w i
  let c := field 32 w (y/2-1)
  decide (y < 2 ∨ c/2048 < a/2048 ∨
    (c/2048 = a/2048 ∧ a%2048 < h.n ∧ h.go (a%2048) e = 2*(c%2048)+2+y%2))

def reduction (g h : Machine) (w : Nat) :=
  allLt g.n (fun i => reduceAt g h w i 0 && reduceAt g h w i 1)

theorem reduce_run {g h : Machine} {b e : Nat → Nat} {w : Nat}
    (ok : reduction g h w = true) (r : run g b e) : run h b e := by
  obtain ⟨s,N,H⟩ := r
  let addr := fun i => field 32 w (s i)
  have step (i) (hi : N ≤ i) : addr (i+1)/2048 < addr i/2048 ∨
      (addr (i+1)/2048 = addr i/2048 ∧ addr i%2048 < h.n ∧
       h.go (addr i%2048) (e i) = 2*(addr (i+1)%2048)+2+b i) := by
    obtain ⟨si,ei,bi,t⟩ := H i hi
    have check := allLt_spec ok _ si
    rw [Bool.and_eq_true] at check
    have tmp : reduceAt g h w (s i) (e i) = true := by
      rcases (show e i = 0 ∨ e i = 1 by omega) with h|h
      · rw [h];exact check.1
      · rw [h];exact check.2
    simp only [reduceAt,decide_eq_true_eq,t,show (2*s (i+1)+2+b i)/2-1=s (i+1) by omega,
      show (2*s (i+1)+2+b i)%2=b i by omega] at tmp
    exact tmp.resolve_left (by omega)
  obtain ⟨a,ha,flat⟩ := eventually_flat (fun i => addr i/2048) N
    (fun i hi => (step i hi).elim (fun t => by omega) (fun t => Nat.le_of_eq t.1))
  refine ⟨fun i => addr i%2048,a,?_⟩
  intro i hi
  have e1 := flat i hi
  obtain ⟨_,ub,eq⟩ := (step i (by omega)).resolve_left (by omega)
  exact ⟨ub,(H i (by omega)).2.1,(H i (by omega)).2.2.1,eq⟩

def labelAt (g : Machine) (w i e : Nat) :=
  let y := g.go i e
  decide (y < 2) || linked (field 16 w i) (field 16 w (y/2-1)) (y%2)

def labels (g : Machine) (w : Nat) :=
  allLt g.n (fun i => labelAt g w i 0 && labelAt g w i 1)

theorem labels_contradiction {u w : Nat} {g : Machine} {e : Nat → Nat} {o : Orbit u}
    (hu : 64 < u) (ok : labels g w = true) (r : run g o.b e) : False := by
  obtain ⟨s,N,H⟩ := r
  refine no_small_den hu o (fun i => field 16 w (s i)) N ?_
  intro i hi
  obtain ⟨si,ei,bi,t⟩ := H i hi
  have check := allLt_spec ok _ si
  rw [Bool.and_eq_true] at check
  have tmp : labelAt g w (s i) (e i) = true := by
    rcases (show e i = 0 ∨ e i = 1 by omega) with h|h
    · rw [h];exact check.1
    · rw [h];exact check.2
  simp only [labelAt,Bool.or_eq_true,decide_eq_true_eq,t,
    show (2*s (i+1)+2+o.b i)/2-1=s (i+1) by omega,
    show (2*s (i+1)+2+o.b i)%2=o.b i by omega] at tmp
  exact tmp.resolve_left (by omega)

end Cold
