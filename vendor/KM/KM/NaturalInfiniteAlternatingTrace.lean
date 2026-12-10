module

public import KM.InfiniteAlternating
public import KM.NaturalAlternatingHorizonProjectivity

/-! Gluing coherent finite-depth càdlàg laws in the natural-rate
construction. The existing rational-trace projective limit supplies the
joint law, and the existing admissible-array decoder recovers whole paths. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped Topology
namespace KM.NaturalInfiniteAlternating
open DiscreteCadlagOscillation

abbrev FinitePath (d : ℕ) := PathSpace.Space (State d)

def traceOfPath {d : ℕ} (f : FinitePath d) : ProjectiveTrace.Trace d :=
  fun q => PathSpace.eval (q : ℝ) f

theorem traceOfPath_measurable (d : ℕ) : Measurable (@traceOfPath d) :=
  Measurable.of_eval fun q => PathSpace.measurable_eval (q : ℝ)

def cellTrace {d : ℕ} (l i : Fin d) (v : ProjectiveTrace.Trace d) : ℚ → ℕ :=
  fun q => v q l i

theorem cellTrace_measurable {d : ℕ} (l i : Fin d) : Measurable (cellTrace l i) :=
  Measurable.of_eval fun q => (measurable_of_countable (fun a : State d => a l i)).comp
    (measurable_pi_apply q)

theorem cell_cadlag {d : ℕ} (f : FinitePath d) (l i : Fin d) :
    IsCadlag (fun t => PathSpace.eval t f l i) :=
  f.property.continuous_comp
    (continuous_of_discreteTopology : Continuous (fun a : State d => a l i))

theorem cellTrace_regular {d : ℕ} (f : FinitePath d) (l i : Fin d) :
    RegularTrace (cellTrace l i (traceOfPath f)) :=
  cadlag_ratTrace_regular (cell_cadlag f l i)

private theorem tendsto_state_iff {Ω : Type*} {d : ℕ} {f : Ω → State d}
    {F : Filter Ω} {a : State d} :
    Tendsto f F (𝓝 a) ↔ ∀ l i, Tendsto (fun ω => f ω l i) F (𝓝 (a l i)) := by
  simp only [nhds_discrete, tendsto_pure, funext_iff, Filter.eventually_all]

theorem finiteState_isCadlag {d : ℕ} {f : ℝ → State d}
    (h : ∀ l i, IsCadlag (fun t => f t l i)) : IsCadlag f := by
  constructor
  · intro t
    exact tendsto_state_iff.mpr fun l i => (h l i).isRightContinuous t
  · intro t
    choose a ha using fun l i => (h l i).tendsto_nhdsLT t
    exact ⟨a, tendsto_state_iff.mpr ha⟩

private theorem measurable_finiteState {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {f : Ω → State d} (h : ∀ l i, Measurable (fun ω => f ω l i)) :
    Measurable f := by
  apply measurable_to_countable'
  intro a
  have he : f ⁻¹' {a} = ⋂ l : Fin d, ⋂ i : Fin d, {ω | f ω l i = a l i} := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq, funext_iff]
  rw [he]
  exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun i =>
    measurableSet_eq_fun (h l i) measurable_const

def finiteDecode {d : ℕ} (v : ProjectiveTrace.Trace d) : FinitePath d :=
  ⟨fun t l i => decodeFunction (cellTrace l i v) t,
    finiteState_isCadlag fun l i => decodeFunction_isCadlag (cellTrace l i v)⟩

theorem finiteDecode_measurable (d : ℕ) : Measurable (@finiteDecode d) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro t
  apply measurable_finiteState
  intro l i
  exact ((DiscreteCadlagOscillation.measurable_eval t).comp
    measurable_decodePath).comp (cellTrace_measurable l i)

theorem finiteDecode_traceOfPath {d : ℕ} (f : FinitePath d) :
    finiteDecode (traceOfPath f) = f := by
  apply Subtype.ext
  funext t l i
  let g : CadlagSpace := ⟨fun t => PathSpace.eval t f l i, cell_cadlag f l i⟩
  exact congrArg (DiscreteCadlagOscillation.eval t) (decodePath_rationalTrace g)

/-- The whole finite square of an actual infinite càdlàg path. -/
def finitePrefix (d : ℕ) (f : InfiniteArraySpace.Space) : FinitePath d :=
  ⟨fun t => restrictArray d (InfiniteArraySpace.eval t f),
    finiteState_isCadlag fun l i => InfiniteArrayDecode.path_cell_isCadlag f l.val i.val⟩

theorem finitePrefix_measurable (d : ℕ) : Measurable (finitePrefix d) :=
  (Measurable.of_eval fun t =>
    (InfiniteArrayDecode.measurable_restrictArray d).comp (InfiniteArraySpace.measurable_eval t)).subtype_mk

theorem finitePrefix_toPath {v : InfiniteArrayDecode.Trace}
    (hv : InfiniteArrayDecode.GoodTrace v) (d : ℕ) :
    finitePrefix d (InfiniteArrayDecode.toPath v) =
      finiteDecode (InfiniteAlternating.restrictTrace d v) := by
  apply Subtype.ext
  funext t l i
  change restrictArray d (InfiniteArraySpace.eval t (InfiniteArrayDecode.toPath v)) l i =
    decodeFunction (cellTrace l i (InfiniteAlternating.restrictTrace d v)) t
  rw [InfiniteArrayDecode.restrict_toPath_eq_decodeFinite hv]
  exact (ite_eq_left (hv.1 l.val i.val)).symm

/-- Whole finite-depth path marginals determine the probability measure on
the actual infinite-array path carrier. -/
theorem measure_eq_of_finitePrefix_eq {μ ν : Measure InfiniteArraySpace.Space}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ d, μ.map (finitePrefix d) = ν.map (finitePrefix d)) : μ = ν := by
  apply InfiniteArrayDecode.measure_eq_of_map_rationalTrace_eq μ ν
  apply InfiniteArrayUniqueness.observationMeasure_ext
  intro d
  have he : InfiniteArrayUniqueness.observationRestrict d ∘ InfiniteArrayDecode.rationalTrace =
      traceOfPath ∘ finitePrefix d := rfl
  rw [Measure.map_map (InfiniteArrayUniqueness.measurable_observationRestrict d)
      InfiniteArrayDecode.measurable_rationalTrace,
    Measure.map_map (InfiniteArrayUniqueness.measurable_observationRestrict d)
      InfiniteArrayDecode.measurable_rationalTrace, he,
    ← Measure.map_map (traceOfPath_measurable d) (finitePrefix_measurable d),
    ← Measure.map_map (traceOfPath_measurable d) (finitePrefix_measurable d), h d]

variable (μ : (d : ℕ) → Measure (FinitePath d)) [∀ d, IsProbabilityMeasure (μ d)]

def finiteTraceLaw (d : ℕ) : Measure (ProjectiveTrace.Trace d) :=
  (μ d).map traceOfPath

instance finiteTraceLaw_probability (d : ℕ) : IsProbabilityMeasure (finiteTraceLaw μ d) :=
  (Measure.isProbabilityMeasure_map_iff (traceOfPath_measurable d).aemeasurable).mpr inferInstance

def rationalLaw : Measure InfiniteArrayDecode.Trace :=
  ProjectiveTrace.infiniteTraceMeasure (finiteTraceLaw μ)

instance rationalLaw_probability : IsProbabilityMeasure (rationalLaw μ) :=
  inferInstanceAs (IsProbabilityMeasure (ProjectiveTrace.infiniteTraceMeasure (finiteTraceLaw μ)))

theorem rationalLaw_marginal (hμ : ProjectiveTrace.Consistent (finiteTraceLaw μ)) (d : ℕ) :
    (rationalLaw μ).map (InfiniteAlternating.restrictTrace d) = finiteTraceLaw μ d := by
  unfold rationalLaw ProjectiveTrace.infiniteTraceMeasure
  rw [Measure.map_map (InfiniteAlternating.measurable_restrictTrace d)
    ProjectiveTrace.measurable_infiniteTrace]
  exact ProjectiveTrace.traceDepthMeasure_glued_marginal (finiteTraceLaw μ) hμ d

theorem rationalLaw_ae_goodTrace (hμ : ProjectiveTrace.Consistent (finiteTraceLaw μ))
    (ha : ∀ d, ∀ᵐ f ∂μ d, ∀ t, Admissible (PathSpace.eval t f))
    (hc : ∀ d, ∀ᵐ f ∂μ d, ∀ t ≤ 0, PathSpace.eval t f = PathSpace.eval 0 f) :
    ∀ᵐ v ∂rationalLaw μ, InfiniteArrayDecode.GoodTrace v := by
  have hfinite (d : ℕ) : ∀ᵐ v ∂finiteTraceLaw μ d,
      (∀ l i : Fin d, RegularTrace (cellTrace l i v)) ∧
      (∀ q : ℚ, Admissible (v q)) ∧ ∀ q : ℚ, q ≤ 0 → v q = v 0 := by
    refine (ae_map_iff (traceOfPath_measurable d).aemeasurable (by
      simp only [Set.ofPred_and, Set.ofPred_forall]
      exact (MeasurableSet.iInter fun l => MeasurableSet.iInter fun i =>
        (cellTrace_measurable l i) measurableSet_regularTrace).inter
        ((MeasurableSet.iInter fun q => (measurable_pi_apply q)
          (Set.to_countable {a : State d | Admissible a}).measurableSet).inter
          (MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
            measurableSet_eq_fun (measurable_pi_apply q) (measurable_pi_apply 0))))).2 ?_
    filter_upwards [ha d, hc d] with f hf hg
    refine ⟨cellTrace_regular f, fun q => hf q, fun q hq => ?_⟩
    simpa only [traceOfPath, Rat.cast_zero] using hg q (by exact_mod_cast hq)
  have h := ae_all_iff (μ := rationalLaw μ) (ι := ℕ) |>.2 (fun d => by
    have hd := hfinite d
    rw [← rationalLaw_marginal μ hμ d] at hd
    exact ae_of_ae_map (InfiniteAlternating.measurable_restrictTrace d).aemeasurable hd)
  filter_upwards [h] with v hv
  refine ⟨?_, fun d => (hv d).2.1, ?_⟩
  · intro l i
    let d := max l i + 1
    exact (hv d).1 ⟨l, by dsimp [d]; omega⟩ ⟨i, by dsimp [d]; omega⟩
  · intro q hq
    funext l i
    let d := max l i + 1
    exact congrFun (congrFun ((hv d).2.2 q hq) ⟨l, by dsimp [d]; omega⟩)
      ⟨i, by dsimp [d]; omega⟩

/-- The glued probability on the genuine admissible infinite-array carrier. -/
def gluedLaw : Measure InfiniteArraySpace.Space :=
  (rationalLaw μ).map InfiniteArrayDecode.toPath

instance gluedLaw_probability : IsProbabilityMeasure (gluedLaw μ) :=
  (Measure.isProbabilityMeasure_map_iff InfiniteArrayDecode.measurable_toPath.aemeasurable).mpr
    inferInstance

/-- Each prefix has its prescribed entire càdlàg law on the evaluation sigma
algebra, so all real-time observations are identified at once. -/
theorem gluedLaw_prefix (hμ : ProjectiveTrace.Consistent (finiteTraceLaw μ))
    (ha : ∀ d, ∀ᵐ f ∂μ d, ∀ t, Admissible (PathSpace.eval t f))
    (hc : ∀ d, ∀ᵐ f ∂μ d, ∀ t ≤ 0, PathSpace.eval t f = PathSpace.eval 0 f) (d : ℕ) :
    (gluedLaw μ).map (finitePrefix d) = μ d := by
  rw [gluedLaw, Measure.map_map (finitePrefix_measurable d) InfiniteArrayDecode.measurable_toPath]
  calc
    _ = (rationalLaw μ).map (finiteDecode ∘ InfiniteAlternating.restrictTrace d) := by
      apply Measure.map_congr
      filter_upwards [rationalLaw_ae_goodTrace μ hμ ha hc] with v hv
      exact finitePrefix_toPath hv d
    _ = (finiteTraceLaw μ d).map finiteDecode := by
      rw [← Measure.map_map (finiteDecode_measurable d) (InfiniteAlternating.measurable_restrictTrace d),
        rationalLaw_marginal μ hμ d]
    _ = μ d := by
      rw [finiteTraceLaw, Measure.map_map (finiteDecode_measurable d) (traceOfPath_measurable d),
        show finiteDecode ∘ traceOfPath = id from funext finiteDecode_traceOfPath, Measure.map_id]

#print axioms gluedLaw_prefix
end KM.NaturalInfiniteAlternating
