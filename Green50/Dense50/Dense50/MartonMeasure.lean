module

public import FBInfoSums
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Measure.Real

public import PFR.ForMathlib.Entropy.RuzsaDist

@[expose] public noncomputable section
open Finset MeasureTheory Sharp.FB
namespace Dense50.MartonBridge

section

variable {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

/-- The probability measure corresponding to an array of masses on a finite alphabet. -/
theorem realise {p : I → ℝ} (hp : Law p) :
    ∃ μ : Measure I, IsProbabilityMeasure μ ∧ ∀ i : I, μ.real {i} = p i := by
  classical
  let μ : Measure I := Measure.sum fun i => ENNReal.ofReal (p i) • Measure.dirac i
  refine ⟨μ, ⟨?_⟩, ?_⟩
  · have e := ENNReal.ofReal_sum_of_nonneg (s := univ) (f := p) (fun i _ => hp.1 i)
    rw [hp.2, ENNReal.ofReal_one] at e
    simpa only [μ,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype,
      smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
      using e.symm
  · intro i
    have e : μ {i} = ENNReal.ofReal (p i) := by
      simp only [μ,Measure.sum_apply _ (measurableSet_singleton i),tsum_fintype,
        smul_apply,smul_eq_mul]
      rw [sum_eq_single i]
      · rw [Measure.dirac_apply_of_mem (Set.mem_singleton i),mul_one]
      · intro j _ h
        rw [Measure.dirac_apply,Set.indicator_of_notMem
          (show j ∉ ({i} : Set I) from h),mul_zero]
      · exact fun h => (h (mem_univ i)).elim
    rw [measureReal_def,e,ENNReal.toReal_ofReal (hp.1 i)]

/-- Pushing an array of masses agrees with taking the distribution of
a measurable function on that same finite probability space. -/
theorem law_map_singleton {F : Type} [MeasurableSpace F] [MeasurableSingletonClass F]
    [DecidableEq F] {p : I → ℝ} {μ : Measure I} [IsProbabilityMeasure μ]
    (hm : ∀ i : I, μ.real {i} = p i) (f : I → F) (a : F) :
    (μ.map f).real {a} = push f p a := by
  rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton a)]
  have e : f ⁻¹' {a} = (↑(univ.filter fun i => f i = a) : Set I) := by
    ext i
    simp only [Set.mem_preimage,Set.mem_singleton_iff,mem_coe,mem_filter,mem_univ,true_and]
  rw [e, ← sum_measureReal_singleton]
  simp only [hm, sum_filter, push]

variable {J E : Type} [MeasurableSpace J]

omit [Fintype I] [MeasurableSingletonClass I] in
theorem law_product_singleton {p : I → ℝ} {q : J → ℝ} {μ : Measure I} {ν : Measure J}
    [IsProbabilityMeasure ν] (hm : ∀ i : I, μ.real {i} = p i)
    (hn : ∀ j : J, ν.real {j} = q j) (a : I × J) :
    (μ.prod ν).real {a} = independent p q a := by
  rcases a with ⟨i,j⟩
  rw [← Set.singleton_prod_singleton,measureReal_prod_prod,hm,hn]
  rfl

/-- The difference distribution in the definition of Ruzsa distance
is the pushforward of the original product law by addition in characteristic two. -/
theorem law_sub_distribution [Fintype J] [MeasurableSingletonClass J]
    [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    [AddCommGroup E] [Module (ZMod 2) E]
    (μ : Measure I) (ν : Measure J) [IsProbabilityMeasure ν] (f : I → E) (g : J → E) :
    ((μ.map f).prod (ν.map g)).map (fun z : E × E => z.1-z.2) =
      (μ.prod ν).map (fun a : I × J => f a.1 + g a.2) := by
  have hf : Measurable f := .of_discrete
  have hg : Measurable g := .of_discrete
  rw [Measure.map_prod_map μ ν hf hg,Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  simp only [Function.comp_def,Prod.map_fst,Prod.map_snd,ZModModule.sub_eq_add]


end

variable {I J E : Type} [Fintype I] [Fintype J] [MeasurableSpace I] [MeasurableSpace J]
  [MeasurableSingletonClass I] [MeasurableSingletonClass J]
  [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Entropy in both libraries uses the natural logarithm. -/
theorem law_entropy {p : I → ℝ} {μ : Measure I} [IsProbabilityMeasure μ]
    (hm : ∀ i : I, μ.real {i} = p i) (f : I → E) :
    ProbabilityTheory.entropy f μ = H (push f p) := by
  rw [ProbabilityTheory.entropy_eq_sum,tsum_fintype,H_negMulLog]
  exact sum_congr rfl fun a _ => congrArg Real.negMulLog (law_map_singleton hm f a)

/-- In characteristic two subtraction and addition coincide. The
probability product on independent copies becomes the mass array pᵢqⱼ. -/
theorem law_rdist [AddCommGroup E] [Module (ZMod 2) E]
    {p : I → ℝ} {q : J → ℝ} {μ : Measure I} {ν : Measure J}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ∀ i : I, μ.real {i} = p i) (hn : ∀ j : J, ν.real {j} = q j)
    (f : I → E) (g : J → E) :
    rdist f g μ ν =
      H (push (fun a : I × J => f a.1 + g a.2) (independent p q)) -
        H (push f p)/2 - H (push g q)/2 := by
  have hm' := law_product_singleton hm hn
  have e : ProbabilityTheory.entropy (fun z : E × E => z.1-z.2)
      ((μ.map f).prod (ν.map g)) =
      ProbabilityTheory.entropy (fun a : I × J => f a.1 + g a.2) (μ.prod ν) := by
    exact congrArg (fun ξ : Measure E => ProbabilityTheory.measureEntropy ξ) (law_sub_distribution μ ν f g)
  rw [rdist_def,e,law_entropy hm' _,law_entropy hm f,law_entropy hn g]

end Dense50.MartonBridge
