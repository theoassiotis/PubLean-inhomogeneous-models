module

public import InhomogeneousModels.BridgeScalarProbabilitySourceAnalytic
public import DetStructures.MarkovFunctions.Path
public import Mathlib.Probability.ConditionalProbability

/-! The scalar determinant law (129) realizes the actual finite probability
of Definition 2.49. The unconditioned process consists of the independent
paths with the prescribed successive scalar transitions. Conditioning is on
both the terminal row and survival of the individual path strips. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.BridgeScalar

open BlockToeplitzBridge

/-- All rows from time zero to time `m+2`, before any path conditioning. -/
abbrev RawHistory (n m : ℕ) := Fin (m+3) → KilledDiscrete.Config n

/-- Attach the fixed start and terminal rows to the actual free configurations. -/
def embedHistory {n m : ℕ} (M : ℕ) (h : History n m) : RawHistory n m :=
  Fin.snoc (Fin.cons (packedRow n).val (fun r => (h r).val)) (terminalRow n M).val

@[simp] theorem embedHistory_zero {n m : ℕ} (M : ℕ) (h : History n m) :
    embedHistory M h 0 = (packedRow n).val := by
  have hzero : (0 : Fin (m+3)) = (0 : Fin (m+2)).castSucc := Fin.ext rfl
  rw [hzero,embedHistory,Fin.snoc_castSucc,Fin.cons_zero]

@[simp] theorem embedHistory_free {n m : ℕ} (M : ℕ) (h : History n m) (r : Fin (m+1)) :
    embedHistory M h r.succ.castSucc = (h r).val := by
  simp only [embedHistory,Fin.snoc_castSucc,Fin.cons_succ]

@[simp] theorem embedHistory_last {n m : ℕ} (M : ℕ) (h : History n m) :
    embedHistory M h (Fin.last (m+2)) = (terminalRow n M).val := by
  simp [embedHistory]

theorem embedHistory_injective {n m : ℕ} (M : ℕ) :
    Function.Injective (@embedHistory n m M) := by
  intro h g he
  funext r
  apply Subtype.ext
  simpa only [embedHistory_free] using congrFun he r.succ.castSucc

/-- The packed start, shifted packed end, and the exact collision test in
each strip. The start condition is automatic under the independent law. -/
def bridgeEvent (steps : ℕ → DiscreteStep) (n M m : ℕ) : Set (RawHistory n m) :=
  {p | p 0 = (packedRow n).val ∧ p (Fin.last (m+2)) = (terminalRow n M).val ∧
    ∀ j : Fin (m+2), KilledDiscrete.SurvivesStep (steps j.val) (p j.castSucc) (p j.succ)}

theorem bridgeEvent_subset_range (steps : ℕ → DiscreteStep) (n M m : ℕ) :
    bridgeEvent steps n M m ⊆ Set.range (embedHistory M) := by
  intro p hp
  let h (r : Fin (m+1)) : W n := ⟨p r.succ.castSucc, (hp.2.2 r.succ).1⟩
  refine ⟨h,?_⟩
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.cases ?_ (fun r => ?_) j) i
  · simpa using hp.2.1.symm
  · simpa using hp.1.symm
  · exact embedHistory_free M h r

private theorem independentMass_probability (a : Rates) (step : DiscreteStep)
    (hs : step.admissible a) {n : ℕ} (x : KilledDiscrete.Config n) :
    DetStructures.CountingProbability (KilledDiscrete.independentMass a step x) := by
  let μ := KilledDiscrete.independentLaw a step x
  let : IsProbabilityMeasure μ := KilledDiscrete.independentLaw_isProbabilityMeasure a step hs x
  have hnon (y : KilledDiscrete.Config n) : 0 ≤ KilledDiscrete.independentMass a step x y :=
    Finset.prod_nonneg fun i _ => KilledDiscrete.mass_nonneg a step hs (x i) (y i)
  have hsum : (∑' y : KilledDiscrete.Config n, μ {y}) = 1 := by
    simpa only [indicator_univ, measure_univ] using
      Measure.tsum_indicator_apply_singleton μ univ MeasurableSet.univ
  have hreal : HasSum (fun y : KilledDiscrete.Config n => KilledDiscrete.independentMass a step x y) 1 := by
    have hf := ENNReal.hasSum_toReal (f := fun y : KilledDiscrete.Config n => μ {y})
      (by rw [hsum]; exact ENNReal.one_ne_top)
    rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top μ _),hsum,ENNReal.toReal_one] at hf
    simpa only [μ,KilledDiscrete.independentLaw_singleton a step hs,ENNReal.toReal_ofReal (hnon _)] using hf
  exact ⟨hnon,hreal.summable,hreal.tsum_eq⟩

/-- Finite history weight of the scheduled independent walks. -/
def independentHistoryMass (a : Rates) (steps : ℕ → DiscreteStep) (n m : ℕ) :
    RawHistory n m → ℝ :=
  DetStructures.MarkovFunctions.pathWeight (DetStructures.delta (packedRow n).val)
    (fun j : Fin (m+2) => KilledDiscrete.independentMass a (steps j.val))

/-- The actual probability law of the scheduled independent walks, before
imposing their endpoints and nonintersection. -/
def independentHistoryLaw (a : Rates) (steps : ℕ → DiscreteStep) (n m : ℕ) :
    Measure (RawHistory n m) :=
  Measure.sum (fun p => ENNReal.ofReal (independentHistoryMass a steps n m p) • Measure.dirac p)

theorem independentHistoryMass_probability (a : Rates) (steps : ℕ → DiscreteStep) (n m : ℕ)
    (hs : ∀ r≤m+1, (steps r).admissible a) :
    DetStructures.CountingProbability (independentHistoryMass a steps n m) :=
  DetStructures.MarkovFunctions.pathWeight_countingProbability
    (DetStructures.delta_countingProbability _) _
    (fun j p => independentMass_probability a (steps j.val) (hs j.val (by omega)) p)

theorem independentHistoryLaw_probability (a : Rates) (steps : ℕ → DiscreteStep) (n m : ℕ)
    (hs : ∀ r≤m+1, (steps r).admissible a) :
    IsProbabilityMeasure (independentHistoryLaw a steps n m) := by
  have h := independentHistoryMass_probability a steps n m hs
  exact (h.2.1.hasSum_iff.mpr h.2.2).isProbabilityMeasure_sum_dirac h.1

@[simp] theorem independentHistoryLaw_singleton (a : Rates) (steps : ℕ → DiscreteStep) {n m : ℕ}
    (p : RawHistory n m) :
    independentHistoryLaw a steps n m {p} = ENNReal.ofReal (independentHistoryMass a steps n m p) :=
  Measure.sum_smul_dirac_singleton

private theorem killedPrefix_prod (a : Rates) (steps : ℕ → DiscreteStep) {n : ℕ}
    (x : W n) (m : ℕ) (h : History n m) :
    killedPrefix a steps x m h = KilledDiscrete.killedMass a (steps 0) x.val (h 0).val *
      ∏ i : Fin m, KilledDiscrete.killedMass a (steps (i.val+1)) (h i.castSucc).val (h i.succ).val := by
  induction m with
  | zero => simp [killedPrefix]
  | succ m ih =>
    rw [killedPrefix,ih,Fin.prod_univ_castSucc]
    simp only [Function.comp_apply,Fin.castSucc_zero,Fin.val_castSucc,Fin.val_last,Fin.succ_castSucc]
    rw [mul_assoc,Fin.succ_last]

private theorem edgeProduct_embed (a : Rates) (steps : ℕ → DiscreteStep) (N M m : ℕ)
    (h : History (1*N) m) :
    (∏ i : Fin (m+2), KilledDiscrete.killedMass a (steps i.val)
      (embedHistory M h i.castSucc) (embedHistory M h i.succ)) =
      killedWeight a steps N M m h := by
  have hfirst : (0 : Fin (m+2)).succ = (0 : Fin (m+1)).succ.castSucc := Fin.ext rfl
  have hprev (i : Fin m) : i.succ.castSucc.castSucc = i.castSucc.succ.castSucc :=
    congrArg Fin.castSucc (Fin.succ_castSucc i).symm
  have hlast : Fin.last (m+1) = (Fin.last m).succ := (Fin.succ_last _).symm
  rw [killedWeight,killedPrefix_prod,Fin.prod_univ_castSucc,Fin.prod_univ_succ]
  simp only [Fin.val_castSucc,Fin.val_succ,Fin.val_last,Fin.castSucc_zero,Fin.succ_castSucc,
    embedHistory_zero,Fin.succ_last,embedHistory_last, Fin.val_zero]
  rw [hfirst,embedHistory_free,hlast,embedHistory_free]
  simp only [hprev,embedHistory_free]

/-- On every fixed free history the killed weight is the independent path
weight restricted by the exact endpoint and strip event. -/
theorem killedWeight_eq_restrict_mass (a : Rates) (steps : ℕ → DiscreteStep) (N M m : ℕ)
    (h : History (1*N) m) :
    killedWeight a steps N M m h = (bridgeEvent steps (1*N) M m).indicator
      (independentHistoryMass a steps (1*N) m) (embedHistory M h) := by
  classical
  let p := embedHistory M h
  rw [←edgeProduct_embed,Set.indicator_apply]
  change (∏ i : Fin (m+2), KilledDiscrete.killedMass a (steps i.val)
    (p i.castSucc) (p i.succ)) = if p ∈ bridgeEvent steps (1*N) M m then
      independentHistoryMass a steps (1*N) m p else 0
  by_cases hp : p ∈ bridgeEvent steps (1*N) M m
  · rw [ite_eq_left hp]
    unfold independentHistoryMass DetStructures.MarkovFunctions.pathWeight
    have hδ : DetStructures.delta (packedRow (1*N)).val (p 0) = 1 := by
      rw [hp.1]
      simp [DetStructures.delta]
    rw [hδ]
    refine (Finset.prod_congr rfl ?_).trans (one_mul _).symm
    intro i _
    exact ite_eq_left (hp.2.2 i)
  · rw [ite_eq_right hp]
    obtain ⟨i,hi⟩ : ∃ i : Fin (m+2), ¬KilledDiscrete.SurvivesStep (steps i.val)
        (p i.castSucc) (p i.succ) := by
      by_contra hn
      apply hp
      refine ⟨embedHistory_zero M h,embedHistory_last M h,?_⟩
      intro i
      by_contra ht
      exact hn ⟨i,ht⟩
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact ite_eq_right hi

private theorem killedWeight_hasSum_normalizer {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) (steps : ℕ → DiscreteStep) (N M m : ℕ)
    (hs : ∀r≤m+1, (steps r).admissible a)
    (hg : ∀r≤m+1, ∀ β, steps r = .geometric β → β*R≤1) :
    HasSum (killedWeight a steps N M m) (normalizer a C (bridgeSymbols steps) N M m) := by
  have hf := bridgeSymbols_holomorphic steps m hs hg
  have hsum := Complex.reCLM.hasSum (weight_hasSum_det_gram hR hC N M m hf)
  change HasSum (fun h => (weight a C (bridgeSymbols steps) N M m h).re)
    (normalizer a C (bridgeSymbols steps) N M m) at hsum
  simpa only [weight_eq_killedWeight (a.spread_nonneg.trans_lt hR) hC steps N M m hs hg,
    Complex.ofReal_re] using hsum

private theorem independent_indicator {a : Rates} (steps : ℕ → DiscreteStep) (n M m : ℕ)
    (p : RawHistory n m) :
    (bridgeEvent steps n M m).indicator (fun q => independentHistoryLaw a steps n m {q}) p =
      ENNReal.ofReal ((bridgeEvent steps n M m).indicator (independentHistoryMass a steps n m) p) := by
  by_cases h : p ∈ bridgeEvent steps n M m
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,independentHistoryLaw_singleton]
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,ENNReal.ofReal_zero]

/-- The probability of the actual endpoint-and-survival event is the scalar
bridge partition, as a nonnegative extended real. -/
theorem bridgeEvent_probability_eq_normalizer {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) (steps : ℕ → DiscreteStep) (N M m : ℕ)
    (hs : ∀r≤m+1, (steps r).admissible a)
    (hg : ∀r≤m+1, ∀ β, steps r = .geometric β → β*R≤1) :
    independentHistoryLaw a steps (1*N) m (bridgeEvent steps (1*N) M m) =
      ENNReal.ofReal (normalizer a C (bridgeSymbols steps) N M m) := by
  let E := bridgeEvent steps (1*N) M m
  let μ := independentHistoryLaw a steps (1*N) m
  let F := E.indicator (fun q => μ {q})
  have hE : MeasurableSet E := Set.to_countable E |>.measurableSet
  have hsupport : Function.support F ⊆ Set.range (embedHistory M) := by
    intro p hp
    apply bridgeEvent_subset_range steps (1*N) M m
    by_contra hne
    exact hp (Set.indicator_of_notMem hne _)
  have hsum := killedWeight_hasSum_normalizer hR hC steps N M m hs hg
  calc
    μ E = ∑' p, F p := (Measure.tsum_indicator_apply_singleton μ E hE).symm
    _ = ∑' h, F (embedHistory M h) := ((embedHistory_injective M).tsum_eq hsupport).symm
    _ = ∑' h, ENNReal.ofReal (killedWeight a steps N M m h) := by
      apply tsum_congr
      intro h
      rw [killedWeight_eq_restrict_mass,←independent_indicator]
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (killedWeight_nonneg a steps N M m hs) hsum.summable,
        hsum.tsum_eq]

/-- The finite determinant law, on attaching the boundary rows, equals the
conditional law of the original independent walks, conditioned on survival
and the prescribed terminal row. -/
theorem bridge_law_map_eq_cond {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) (steps : ℕ → DiscreteStep) (N M m : ℕ)
    (hs : ∀r≤m+1, (steps r).admissible a)
    (hg : ∀r≤m+1, ∀ β, steps r = .geometric β → β*R≤1)
    (hp : Positivity a C (bridgeSymbols steps) N M m) :
    (law a C (bridgeSymbols steps) N M m).map (embedHistory M) =
      ProbabilityTheory.cond (independentHistoryLaw a steps (1*N) m) (bridgeEvent steps (1*N) M m) := by
  let E := bridgeEvent steps (1*N) M m
  let μ := independentHistoryLaw a steps (1*N) m
  let ν := law a C (bridgeSymbols steps) N M m
  have hE : MeasurableSet E := Set.to_countable E |>.measurableSet
  have he : Measurable (@embedHistory (1*N) m M) := measurable_of_countable _
  apply Measure.ext_of_singleton
  intro p
  change (ν.map (embedHistory M)) {p} = ProbabilityTheory.cond μ E {p}
  rw [Measure.map_apply he (measurableSet_singleton p),ProbabilityTheory.cond_apply hE]
  by_cases h : p ∈ Set.range (@embedHistory (1*N) m M)
  · obtain ⟨q,rfl⟩ := h
    have hpre : embedHistory M ⁻¹' {embedHistory M q} = {q} := by
      ext h
      simp only [Set.mem_preimage, Set.mem_singleton_iff, (embedHistory_injective M).eq_iff]
    have hnum : μ (E ∩ {embedHistory M q}) = ENNReal.ofReal (killedWeight a steps N M m q) := by
      rw [killedWeight_eq_restrict_mass,←independent_indicator]
      by_cases hmem : embedHistory M q ∈ E
      · have hset : E ∩ {embedHistory M q} = {embedHistory M q} :=
          Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hmem)
        rw [hset,Set.indicator_of_mem hmem]
      · have hset : E ∩ {embedHistory M q} = ∅ := by
          ext p
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
          exact iff_false_intro (fun ⟨hp,heq⟩ => hmem (heq ▸ hp))
        rw [hset,measure_empty,Set.indicator_of_notMem hmem]
    rw [hpre,hnum,bridgeEvent_probability_eq_normalizer hR hC steps N M m hs hg]
    have hZ : 0 < normalizer a C (bridgeSymbols steps) N M m := hp.partition_pos
    rw [law_singleton, discrete_bridge_mass_eq_killed (a.spread_nonneg.trans_lt hR) hC steps N M m hs hg,
      ENNReal.ofReal_div_of_pos hZ,div_eq_mul_inv,mul_comm]
  · have hpre : embedHistory M ⁻¹' {p} = (∅ : Set (History (1*N) m)) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false]
      exact iff_false_intro (fun hq => h ⟨q,hq⟩)
    have hne : p ∉ E := fun hp => h (bridgeEvent_subset_range steps (1*N) M m hp)
    have hset : E ∩ {p} = ∅ := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
      exact iff_false_intro (fun ⟨hq,heq⟩ => hne (heq ▸ hq))
    rw [hpre,hset,measure_empty,measure_empty,mul_zero]

end InhomogeneousModels.BridgeScalar
