import Ding.Bounds

namespace Ding.Scale
variable (p : Scale)

/-- Equal endpoint data cancel all boundary corrections after any refinement. -/
theorem refine_difference (e : ℕ) :
    ∃ a b : ℤ, ∀ i j n m, frame i n = frame j m →
      ∀ s r : ℕ, s < 4^(e+1) → r < 4^(e+1) →
        p.Z (4^(e+1)*i+s) (4^(e+1)*n+r) - p.Z (4^(e+1)*j+s) (4^(e+1)*m+r) =
          a * (p.X i n - p.X j m) + b * (p.Y i n - p.Y j m) := by
  induction e with
  | zero =>
    refine ⟨1,0,?_⟩
    intro i j n m h s r hs hr
    simp only [zero_add, pow_one] at *
    rw [step_z,step_z,edge_eq p.z h hs hr]
    ring
  | succ e ih =>
    obtain ⟨a,b,ih⟩ := ih
    refine ⟨2*b, a+2*b, ?_⟩
    intro i j n m h s r hs hr
    obtain ⟨u,v,hu,hv,rfl⟩ := split_digit hs
    obtain ⟨c,d,hc,hd,rfl⟩ := split_digit hr
    have t := ih _ _ _ _ (frame_step h hu hc) v d hv hd
    rw [step_x,step_x,step_y,step_y, edge_eq p.x h hu hc, edge_eq p.y h hu hc] at t
    have expand (q k t : ℕ) :
        4^(e+1+1)*q+(4^(e+1)*k+t) = 4^(e+1)*(4*q+k)+t := by ring
    simp only [expand]
    rw [t]
    ring

noncomputable def baseX (n : ℕ) := p.X (p.anchor n) n
noncomputable def baseY (n : ℕ) := p.Y (p.anchor n) n

/-- Every radix-four subsequence of the maximum, from positive depth on,
is a linear combination of two fixed sequences plus a function of a finite profile. -/
theorem transfer (e r : ℕ) (hr : r < 4^(e+1)) :
    ∃ a b : ℤ, ∀ n m, p.profile n = p.profile m →
      p.top (4^(e+1)*n+r) - a*p.baseX n - b*p.baseY n =
      p.top (4^(e+1)*m+r) - a*p.baseX m - b*p.baseY m := by
  obtain ⟨a,b,ab⟩ := p.refine_difference e
  refine ⟨a,b,?_⟩
  have forward : ∀ n m, p.profile n = p.profile m →
      p.top (4^(e+1)*n+r) - a*p.baseX n - b*p.baseY n ≤
      p.top (4^(e+1)*m+r) - a*p.baseX m - b*p.baseY m := by
    intro n m h
    let k := 4^(e+1)
    have hk : 0 < k := Nat.pow_pos (by decide)
    let w := p.winner (k*n+r)
    let i := w/k
    let s := w%k
    have hs : s < 4^(e+1) := Nat.mod_lt _ hk
    have best : p.top (k*n+r) = p.Z (k*i+s) (k*n+r) := by
      unfold i s
      rw [Nat.div_add_mod]
      rfl
    have near : p.X (p.anchor n) n - p.X i n ≤ 6000 := by
      by_contra! far
      have gap := p.dominates far e s r hs hr
      exact (not_lt_of_ge (p.Z_le _ _)) (best.trans_lt gap)
    have entry : (frame i n, p.X i n - p.baseX n, p.Y i n - p.baseY n) ∈ p.profile m := by
      rw [← h]
      exact ⟨i,near,rfl⟩
    obtain ⟨j,_,eqs⟩ := entry
    simp only [Prod.mk.injEq] at eqs
    obtain ⟨hf,hx,hy⟩ := eqs
    have dx : p.X i n - p.X j m = p.baseX n - p.baseX m := by
      unfold baseX at *
      omega
    have dy : p.Y i n - p.Y j m = p.baseY n - p.baseY m := by
      unfold baseY at *
      omega
    have result := ab i j n m hf.symm s r hs hr
    rw [dx, dy, ← best] at result
    have le := p.Z_le (4^(e+1)*j+s) (4^(e+1)*m+r)
    dsimp only [k] at result
    linarith only [result,le]
  exact fun n m h => le_antisymm (forward n m h) (forward m n h.symm)

end Ding.Scale
