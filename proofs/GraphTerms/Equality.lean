import GraphTerms.Construction
import GraphTerms.Optimum

noncomputable section
open Finset
open scoped Classical
namespace GraphTerms

variable {C I V T : VSet} {G : Graph} {p : ℕ → ℕ} {n k : ℕ}

lemma pad_strict (hn : 7 ≤ n) : optimum (n+2) < 2*optimum n + 2 := by
  let k := n.sqrt
  let t := k+(n+2)/k
  have hk : 2 ≤ k := Nat.le_sqrt.mpr (by omega)
  have ku : k ≤ n := Nat.sqrt_le_self n
  have hq : 2 ≤ (n+2)/k := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
    have low : k*k ≤ n := Nat.sqrt_le n
    nlinarith
  have ht : k+2 ≤ t := by unfold t;omega
  have hd := plane_price (show 1 ≤ k by omega) ku (show 2 ≤ t-1 by omega)
  have ub := optimum_le (show 1 ≤ k by omega) (show k ≤ n+2 by omega)
  have eq : 2*plane n k (t-1)+2-price (n+2) k =
       ((k:ℤ)-2)*(2^(t-2)-2^(k-1)-1) := by
    change _ - plane (n+2) k t = _
    unfold plane adjCost
    have pow : (2:ℤ)^(t-2) = 2*2^(t-1-2) := by
      rw [mul_comm,←pow_succ,show t-1-2+1=t-2 by omega]
    rw [pow,Nat.cast_sub (by omega : 1 ≤ t)]
    push_cast
    ring
  change _ < 2*price n k+2
  by_cases two : k = 2
  · have st : k < (n+2).sqrt := by
      rw [←Nat.succ_le_iff,Nat.le_sqrt,two]
      omega
    have lt := strict_left (show 1 ≤ k by omega) st
    have z : (k:ℤ)-2=0 := by omega
    rw [z,zero_mul] at eq
    omega
  have pw : (2:ℤ)^k ≤ 2^(t-2) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) (show k ≤ t-2 by omega)
  rw [show (2:ℤ)^k=2^(k-1)*2 by rw [←pow_succ,Nat.sub_add_cancel (by omega)]] at pw
  have le : (2:ℤ) ≤ 2^(k-1) := by
    exact_mod_cast (show 2^1 ≤ 2^(k-1) from Nat.pow_le_pow_right (by decide) (by omega))
  have pos := mul_pos (show 0 < (k:ℤ)-2 by omega)
    (show (0:ℤ)<2^(t-2)-2^(k-1)-1 by omega)
  omega

lemma Removable.strict (con : Conn G V) (big : 9 ≤ V.card) (h : Removable G V) :
    optimum V.card < F G V := by
  obtain ⟨A,B,rfl,d,ca,x,y,e,rfl⟩ := h
  have size : ({x,y}:VSet).card = 2 := by simp [e.ne]
  have large : (A ∪ {x,y}).card = A.card+2 := by rw [card_union_of_disjoint d,size]
  have ab : A ≠ A ∪ {x,y} := fun h => by have := congrArg card h; omega
  obtain ⟨a,ha,b,hb,adj⟩ := con.2 A subset_union_left ca.1 ab
  have sub : b ∈ ({x,y}:VSet) := (mem_union.mp (mem_sdiff.mp hb).1).resolve_left (mem_sdiff.mp hb).2
  have maxone : ∀ T ⊆ ({x,y}:VSet), Ind G T → T.card ≤ 1 := by
    intro T t it
    by_contra! gt
    have eq := eq_of_subset_of_card_le t (by omega)
    subst T
    exact it (by simp) (by simp) e
  have l := projection_edge d maxone ha sub adj
  rw [size] at l
  change (F G A+1)*2 ≤ F G (A ∪ {x,y}) at l
  rw [large]
  have h := (lower ca).opt
  have := pad_strict (show 7 ≤ A.card by omega)
  omega

lemma Groups.strict_noncomplete (g : Groups G C I p) (hc : C.Nonempty)
    (hl : ∀ i ∈ C, 2 ≤ sizes I p i) (nc : ¬Complete G C) :
    cost C (sizes I p) < F G (C ∪ I) := by
  have h := g.score (Subset.rfl : C ⊆ C) hl
  have b := noncomplete_bonus nc
  have c := Nat.mul_le_mul_left (2^(C.card-1)) (universal_cover G C)
  have co := cost_eq hc (fun i hi => g.pos hi)
  have eq := pow_split (card_pos.mpr hc)
  rw [eq] at h b co
  nlinarith only [h,b,c,co,card_pos.mpr hc]

lemma extra_term {i v : ℕ} (cl : Complete G T) (out : i ∉ T) (vt : v ∈ T)
    (adj : G.Adj i v) : alt (val G) (insert i T) ≠ 0 := by
  let S := T.filter (fun u => ¬G.Adj i u)
  have st : S ⊆ T := filter_subset _ _
  have less : S.card < T.card := card_lt_card
    ⟨st,fun sub => (mem_filter.mp (sub vt)).2 adj⟩
  have eq : alt (fun A => val G (insert i A)) T = alt (val G) S := by
    unfold alt
    rw [←sum_subset (powerset_mono.mpr st)]
    · refine sum_congr rfl fun A ha => ?_
      have aa := mem_powerset.mp ha
      have ai : Ind G A ↔ Ind G (insert i A) := by
        constructor
        · intro x
          by_contra n
          obtain ⟨w,hw,e⟩ := touches x (notMem_mono (aa.trans st) out) n
          exact (mem_filter.mp (aa hw)).2 e
        · exact fun x => x.sub (subset_insert _ _)
      simp only [val,ai]
    · intro A ha na
      have bad : ¬Ind G (insert i A) := by
        intro x
        apply na
        exact mem_powerset.mpr fun u hu => mem_filter.mpr
          ⟨mem_powerset.mp ha hu,x (mem_insert_self _ _) (mem_insert_of_mem hu)⟩
      simp [val,bad]
  rw [alt_insert _ out, eq, cl.alt_val,(cl.sub st).alt_val]
  omega

lemma Groups.strict_extra (g : Groups G C I p) (cl : Complete G C)
    {i v : ℕ} (hi : i ∈ I) (hv : v ∈ C) (adj : G.Adj i v) (ne : p i ≠ v) :
    cost C (sizes I p) < F G (C ∪ I) := by
  rw [union_comm,split_F _ g.dis.symm,←sum_payoff C I p g.into]
  apply sum_lt_sum (g.complete_fiber cl)
  refine ⟨{i},mem_powerset.mpr (singleton_subset_iff.mpr hi),?_⟩
  let J := ({p i}:VSet)
  have jc : J ⊆ C := singleton_subset_iff.mpr (g.into _ hi)
  let D := C.powerset.filter (fun T => alt (val G) ({i} ∪ T) ≠ 0)
  have sub : interval J C ⊂ D := by
    constructor
    · intro T ht
      obtain ⟨jt,tc⟩ := (interval_mem jc).mp ht
      have out : i ∉ T := fun e => disjoint_left.mp g.dis (tc e) hi
      exact mem_filter.mpr ⟨mem_powerset.mpr tc, by
        rw [singleton_union]; exact extra_term (cl.sub tc) out (singleton_subset_iff.mp jt) (g.link _ hi)⟩
    · intro h
      have inside : ({v}:VSet) ∈ D := by
        have a := singleton_subset_iff.mpr hv
        have no : i ∉ ({v}:VSet) := fun e => disjoint_left.mp g.dis (a e) hi
        exact mem_filter.mpr ⟨mem_powerset.mpr a, by
          rw [singleton_union];exact extra_term (cl.sub a) no (mem_singleton_self _) adj⟩
      have e := ((interval_mem jc).mp (h inside)).1
      exact ne (mem_singleton.mp (e (mem_singleton_self _)))
  have h := card_lt_card sub
  rw [interval_card jc,show J.card=1 by simp [J]] at h
  simpa only [payoff,image_singleton,singleton_ne_empty,ite_false,card_singleton,
    ite_true,fiber,D] using h

end GraphTerms
