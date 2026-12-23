module
public import Dense50.WeightCoset
/-! The same real-valued test distinguishes the sum from its average on
every affine coset of sufficiently small codimension. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
@[expose] public noncomputable section
open Finset Real Sharp.FB
open scoped Classical
namespace Dense50.Lower
variable {I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] [DecidableEq D]

variable {d b n : ℕ} {η : ℝ}

def distinguishes {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] [Module F G]
    (p : Point G) (f : G → ℝ) (η : ℝ) (T : Flat G) (v : G) :=
  η < expect p f - expect (uni T) (fun t => expect p (fun x => f (v+t.val+x)))

lemma average_gap {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] [Module F G]
    (p : Point G) (f : G → ℝ) (T : Flat G) (v : G) :
    expect p f - expect (uni T) (fun t => expect p (fun x => f (v+t.val+x))) =
    expect (uni T) (fun t => gap p f (v+t.val)) := by
  unfold gap
  change _ = ∑ t, (uni T).p t*(expect p f - expect p (fun x => f (v+t.val+x)))
  simp only [mul_sub,sum_sub_distrib,←sum_mul,(uni T).law.2,one_mul]
  rfl

lemma test_affine (p : Point (Rows d b)) (q : Point (Row n)) (pe : 0 < η)
    (pd : 0 < d) (pb : 0 < b)
    (h : TestFor p weightAll ((d:ℝ)*b) η) :
    ∃ f : Ambient d b n → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
    ∀ (T : Flat (Ambient d b n)), (codim T : ℝ) ≤ (d:ℝ)*b/32 →
        ∀ v, distinguishes (p.pair q) f η T v := by
  obtain ⟨f,hf,k⟩ := h
  refine ⟨fun z => f z.1,fun z => hf _,?_⟩
  intro T ht v
  rw [distinguishes,average_gap]
  let w (t : T) := weightAll ((v+t.val).1)
  let l (t : T) := gap (p.pair q) (fun z => f z.1) (v+t.val)
  have a : 21/10*η * expect (uni T) w ≤ (d:ℝ)*b * expect (uni T) l := by
    unfold expect
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro t _
    rw [mul_left_comm _ ((uni T).p t),mul_left_comm ((d:ℝ)*b) ((uni T).p t)]
    apply mul_le_mul_of_nonneg_left _ ((uni T).law.1 t)
    unfold l
    rw [gap_project]
    exact k _
  have u : 31/64*((d:ℝ)*b) ≤ expect (uni T) w := avg_weight T v ht
  change η < expect (uni T) l
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (d:ℝ)*b)
  linarith only [a,mul_le_mul_of_nonneg_left u pe.le,
    (by positivity : 0 < (d:ℝ)*b*η)]

omit [DecidableEq I] in
theorem padded_transfer (L r : I → ℕ) (o : ∀ i, Odd (L i)) (c : ∀ i, L i ∣ b) :
    (∑ i, unifOn (filled_ne n d (r i) (o i) (c i))) =
      (independentBlocks (Fin d) (∑ i, unifOn (shape_ne (o i) (c i)))).pair
        (∑ i, unifOn (pad_ne n (r i-d*(b/L i)))) := by
  let a i := unifOn (shape_ne (o i) (c i))
  let z i := unifOn (pad_ne n (r i-d*(b/L i)))
  have u (i) : unifOn (filled_ne n d (r i) (o i) (c i)) =
      (independentBlocks (Fin d) (a i)).pair (z i) := by
    unfold a
    rw [← unif_blocks (Fin d) (shape_ne (o i) (c i))]
    exact pair_set _ _
  rw [sum_congr rfl (fun i _ => u i),pair_all,blocks_sum]

def avoid (p : Point (Ambient d b n)) (η R : ℝ) :=
    ∃ f : Ambient d b n → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      ∀ T : Flat (Ambient d b n), (codim T:ℝ) ≤ R → ∀ v, distinguishes p f η T v

def witnessSet (r : I → ℕ) (η R : ℝ) :=
  ∃ d b n : ℕ, ∃ A : I → Finset (Ambient d b n), ∃ a : ∀ i, (A i).Nonempty,
    (∀ i, (A i).card * 2^(r i) = Fintype.card (Ambient d b n)) ∧
    (∀ i j, r i = r j → A i = A j) ∧ avoid (∑ i, unifOn (a i)) η R

def c₀ : ℝ := 1/(96*36*2048^2)

theorem from_scale (r : I → ℕ) (i₀ : I) (hr : ∀ i, 1 ≤ r i)
    (hmin : ∀ i, r i₀ ≤ r i)
    {R : ℝ} (pr : 0 < R) (pe : 0 < η) (he : η ≤ 1/4)
    (hyp : ∀ S : Finset I, 2 ≤ S.card → η^2*R^(S.card-1) ≤ ∏ i ∈ S,(r i:ℝ)) :
    witnessSet r η (c₀*R) := by
  obtain ⟨b,m,o,e,k,a,h⟩ := block_parameters i₀ r η R (hr i₀) hmin pr hyp
  let d := r i₀
  have pd : 0 < d := hr i₀
  have pb := o.pos
  let _ : NeZero d := ⟨pd.ne'⟩
  let L i := m (r i)
  let n := ∑ i,r i
  let A i := filled n d b (L i) (r i)
  have e₁ : ∀ i, Odd (L i) := fun i => (k i).1
  have e₂ : ∀ i, L i ∣ b := fun i => (k i).2.1
  have hA (i) : (A i).Nonempty := filled_ne n d (r i) (e₁ i) (e₂ i)
  refine ⟨d,b,n,A,hA,?_,?_,?_⟩
  · intro i
    have y : r i ≤ n := single_le_sum (fun j _ => Nat.zero_le (r j)) (mem_univ i)
    exact filled_size (e₁ i) (e₂ i) (k i).2.2 y
  · intro i j u
    simp only [A,L,u]
  let z i := unifOn (shape_ne (e₁ i) (e₂ i))
  have p := row_profile i₀ L o e e₁ e₂
  have u : TestFor (independentBlocks (Fin d) (∑ i,z i)) weightAll ((d:ℝ)*b) η := by
    rcases h with h|h
    · have a := p.plain_test (Fin d) he (fun i hi => by
        change tie (m (r i)) = 1
        rw [h i hi,tie_one])
      simpa only [Fintype.card_fin,z] using a
    have w : 2048*η ≤ √(Fintype.card (Fin d)) *
        ∏ i ∈ univ.erase i₀, tie (L i) := by rw [Fintype.card_fin]; exact h
    simpa only [Fintype.card_fin,z] using p.ramp_test (Fin d) pe he w
  have t := padded_transfer (d:=d) (n:=n) L r e₁ e₂
  change (∑ i, unifOn (hA i)) = _ at t
  rw [t]
  obtain ⟨f,hf,g⟩ := test_affine _ (∑ i, unifOn (pad_ne n (r i-d*(b/L i)))) pe pd pb u
  refine ⟨f,hf,fun T ht => g T (ht.trans ?_)⟩
  push_cast at a
  exact a

#print axioms from_scale
end Dense50.Lower
