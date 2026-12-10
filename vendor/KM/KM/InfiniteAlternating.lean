module

public import KM.AlternatingTrace
public import KM.InfiniteArrayDecode
public import KM.InfiniteArrayUniqueness

/-! The actual infinite-depth packed alternating process. Whole rational
traces are glued from the checked finite-depth path laws and measurably decoded
to genuine càdlàg admissible paths. No consistency or process-law premise is
supplied by a caller. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.InfiniteAlternating
open BoundedAlternating AlternatingTrace InfiniteArrayDecode

/-- Restrict the entire rational trace to one finite square. -/
def restrictTrace (d : ℕ) (v : InfiniteArrayDecode.Trace) : ProjectiveTrace.Trace d :=
  fun q => KM.restrictArray d (v q)

theorem measurable_restrictTrace (d : ℕ) : Measurable (restrictTrace d) :=
  Measurable.of_eval fun q => (InfiniteArrayDecode.measurable_restrictArray d).comp
    (measurable_pi_apply q)

/-- Actual probability law of the glued whole rational-time infinite array. -/
def rationalLaw (E : Environment) : Measure InfiniteArrayDecode.Trace :=
  ProjectiveTrace.infiniteTraceMeasure (finiteTraceMeasure E)

instance rationalLaw_probability (E : Environment) : IsProbabilityMeasure (rationalLaw E) :=
  inferInstanceAs (IsProbabilityMeasure
    (ProjectiveTrace.infiniteTraceMeasure (finiteTraceMeasure E)))

theorem rationalLaw_marginal (E : Environment) (d : ℕ) :
    (rationalLaw E).map (restrictTrace d) = finiteTraceMeasure E d := by
  unfold rationalLaw ProjectiveTrace.infiniteTraceMeasure
  rw [Measure.map_map (measurable_restrictTrace d) ProjectiveTrace.measurable_infiniteTrace]
  exact ProjectiveTrace.traceDepthMeasure_glued_marginal (finiteTraceMeasure E)
    (finiteTraceMeasure_consistent E) d

/-- The glued rational trace meets the explicit Borel decoder criterion. -/
theorem rationalLaw_ae_goodTrace (E : Environment) :
    ∀ᵐ v ∂rationalLaw E, InfiniteArrayDecode.GoodTrace v := by
  have hr : ∀ᵐ v ∂rationalLaw E, ∀ d : ℕ, ∀ l i : Fin d,
      DiscreteCadlagOscillation.RegularTrace (fun q : ℚ => restrictTrace d v q l i) := by
    rw [ae_all_iff]
    intro d
    have h : ∀ᵐ w ∂(rationalLaw E).map (restrictTrace d), ∀ l i : Fin d,
        DiscreteCadlagOscillation.RegularTrace (fun q : ℚ => w q l i) := by
      rw [rationalLaw_marginal]
      exact finiteTraceMeasure_ae_regular E d
    exact ae_of_ae_map (measurable_restrictTrace d).aemeasurable h
  have ha : ∀ᵐ v ∂rationalLaw E, ∀ d : ℕ, ∀ q : ℚ,
      KM.Admissible (restrictTrace d v q) := by
    rw [ae_all_iff]
    intro d
    have h : ∀ᵐ w ∂(rationalLaw E).map (restrictTrace d), ∀ q : ℚ,
        KM.Admissible (w q) := by
      rw [rationalLaw_marginal]
      exact finiteTraceMeasure_ae_admissible E d
    exact ae_of_ae_map (measurable_restrictTrace d).aemeasurable h
  have hc : ∀ᵐ v ∂rationalLaw E, ∀ d : ℕ, ∀ q : ℚ, q ≤ 0 →
      restrictTrace d v q = restrictTrace d v 0 := by
    rw [ae_all_iff]
    intro d
    have h : ∀ᵐ w ∂(rationalLaw E).map (restrictTrace d), ∀ q : ℚ,
        q ≤ 0 → w q = w 0 := by
      rw [rationalLaw_marginal]
      exact finiteTraceMeasure_ae_constant_nonpositive E d
    exact ae_of_ae_map (measurable_restrictTrace d).aemeasurable h
  filter_upwards [hr, ha, hc] with v hr ha hc
  refine ⟨?_, ha, ?_⟩
  · intro l i
    let d := max l i + 1
    exact hr d ⟨l, by dsimp [d]; omega⟩ ⟨i, by dsimp [d]; omega⟩
  · intro q hq
    funext l i
    let d := max l i + 1
    exact congrFun (congrFun (hc d q hq) ⟨l, by dsimp [d]; omega⟩)
      ⟨i, by dsimp [d]; omega⟩

                                                                        
def processMeasure (E : Environment) : Measure InfiniteArraySpace.Space :=
  (rationalLaw E).map InfiniteArrayDecode.toPath

instance processMeasure_probability (E : Environment) :
    IsProbabilityMeasure (processMeasure E) := by
  unfold processMeasure
  infer_instance

/-- Finite coordinates decoded from a whole finite-depth rational trace. -/
def decodeFinite (d : ℕ) (t : ℝ) (v : ProjectiveTrace.Trace d) : KM.State d :=
  fun l i => DiscreteCadlag.rightDecode (fun q : ℚ => v q l i) t

theorem measurable_decodeFinite (d : ℕ) (t : ℝ) : Measurable (decodeFinite d t) := by
  apply measurable_to_countable'
  intro a
  have he : (decodeFinite d t) ⁻¹' {a} =
      ⋂ l : Fin d, ⋂ i : Fin d,
        {v : ProjectiveTrace.Trace d | DiscreteCadlag.rightDecode (fun q : ℚ => v q l i) t = a l i} := by
    ext v
    simp [decodeFinite, funext_iff]
  rw [he]
  apply MeasurableSet.iInter
  intro l
  apply MeasurableSet.iInter
  intro i
  have hm : Measurable (fun v : ProjectiveTrace.Trace d => fun q : ℚ => v q l i) :=
    Measurable.of_eval (fun q => (measurable_of_countable
      (fun a : KM.State d => a l i)).comp (measurable_pi_apply q))
  exact measurableSet_eq_fun ((DiscreteCadlag.measurable_rightDecode t).comp hm) measurable_const

theorem restrict_toPath_eq_decodeFinite {v : InfiniteArrayDecode.Trace}
    (hv : InfiniteArrayDecode.GoodTrace v) (d : ℕ) (t : ℝ) :
    KM.restrictArray d (InfiniteArraySpace.eval t (InfiniteArrayDecode.toPath v)) =
      decodeFinite d t (restrictTrace d v) :=
  InfiniteArrayDecode.restrict_toPath_eq_decodeFinite hv d t

theorem decodeFinite_traceOfSample {d : ℕ} (ω : Sample d) (t : ℝ) :
    decodeFinite d t (traceOfSample ω) = process t ω := by
  funext l i
  exact rightDecode_traceOfSample ω l i t

/-- Every finite-depth finite-dimensional law is that of the actual constructed
clock/skeleton process, including positive first times and repeated times. -/
theorem processMeasure_fdd (E : Environment) (d k : ℕ)
    (times : Fin (k + 1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (k + 1) → KM.State d) :
    processMeasure E {ω | (fun j => KM.restrictArray d (InfiniteArraySpace.eval (times j) ω)) = a} =
      ENNReal.ofReal (DetStructures.fdd (BoundedAlternating.kernel E d)
        (DetStructures.delta (KM.packed d)) (fun j => (times j : ℝ)) a) := by
  have hB : MeasurableSet {ω : InfiniteArraySpace.Space |
      (fun j => KM.restrictArray d (InfiniteArraySpace.eval (times j) ω)) = a} :=
    (Measurable.of_eval fun j => (InfiniteArrayDecode.measurable_restrictArray d).comp (InfiniteArraySpace.measurable_eval (times j)))
      (measurableSet_singleton a)
  have hD : MeasurableSet {v : ProjectiveTrace.Trace d |
      (fun j => decodeFinite d (times j) v) = a} :=
    (Measurable.of_eval fun j => measurable_decodeFinite d (times j)) (measurableSet_singleton a)
  rw [processMeasure, Measure.map_apply InfiniteArrayDecode.measurable_toPath hB]
  calc
    _ = rationalLaw E {v | (fun j => decodeFinite d (times j) (restrictTrace d v)) = a} := by
      apply measure_congr
      filter_upwards [rationalLaw_ae_goodTrace E] with v hv
      apply propext
      change ((fun j => KM.restrictArray d (InfiniteArraySpace.eval (times j)
        (InfiniteArrayDecode.toPath v))) = a ↔ _)
      simp only [restrict_toPath_eq_decodeFinite hv]
    _ = ((rationalLaw E).map (restrictTrace d))
        {v | (fun j => decodeFinite d (times j) v) = a} := by
      rw [Measure.map_apply (measurable_restrictTrace d) hD]
      rfl
    _ = finiteTraceMeasure E d {v | (fun j => decodeFinite d (times j) v) = a} := by
      rw [rationalLaw_marginal]
    _ = pathLaw E (KM.packed d)
        {ω | (fun j => decodeFinite d (times j) (traceOfSample ω)) = a} := by
      rw [finiteTraceMeasure, Measure.map_apply (measurable_traceOfSample d) hD]
      rfl
    _ = pathLaw E (KM.packed d) {ω | (fun j => process (times j) ω) = a} := by
      congr 1
      ext ω
      simp only [decodeFinite_traceOfSample]
    _ = _ := pathLaw_fdd E (KM.packed d) times hmono a

                                                                            
theorem processMeasure_processLaw (E : Environment) :
    InfiniteArraySpace.ProcessLaw E (processMeasure E) :=
  ⟨inferInstance, processMeasure_fdd E⟩

/-- Existence and uniqueness on the actual càdlàg admissible path carrier. -/
theorem construction (E : Environment) : InfiniteArraySpace.ConstructionTarget E := by
  refine ⟨processMeasure E, processMeasure_processLaw E, ?_⟩
  intro μ hμ
  exact InfiniteArrayUniqueness.processLaw_unique hμ (processMeasure_processLaw E)

/-- The fixed-time infinite-array law of the actual path process. -/
def fixedTimeLaw (E : Environment) (t : ℝ) : Measure KM.InfiniteState :=
  (processMeasure E).map (InfiniteArraySpace.eval t)

instance fixedTimeLaw_probability (E : Environment) (t : ℝ) :
    IsProbabilityMeasure (fixedTimeLaw E t) := by
  unfold fixedTimeLaw
  infer_instance

theorem measurableSet_infiniteAdmissible :
    MeasurableSet {a : KM.InfiniteState | KM.InfiniteAdmissible a} := by
  simp only [KM.InfiniteAdmissible, ofPred_forall]
  apply MeasurableSet.iInter
  intro d
  exact (InfiniteArrayDecode.measurable_restrictArray d)
    (Set.to_countable {a : KM.State d | KM.Admissible a} |>.measurableSet)

theorem fixedTimeLaw_admissible (E : Environment) (t : ℝ) :
    fixedTimeLaw E t {a | ¬ KM.InfiniteAdmissible a} = 0 := by
  have hB : MeasurableSet {a : KM.InfiniteState | ¬ KM.InfiniteAdmissible a} :=
    measurableSet_infiniteAdmissible.compl
  rw [fixedTimeLaw, Measure.map_apply (InfiniteArraySpace.measurable_eval t) hB]
  have he : InfiniteArraySpace.eval t ⁻¹' {a | ¬ KM.InfiniteAdmissible a} = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact ω.property.2.1 t
  rw [he]
  exact measure_empty

theorem fixedTimeLaw_finite (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (d : ℕ) (a : KM.State d) :
    fixedTimeLaw E t {b | KM.restrictArray d b = a} = KM.pushBlockMass E.rates t (KM.packed d) a := by
  have h := processMeasure_fdd E d 0 (fun _ => ⟨t, ht⟩)
    (fun _ _ _ => le_refl _) (fun _ => a)
  have he : {ω : InfiniteArraySpace.Space |
      (fun _ : Fin 1 => KM.restrictArray d (InfiniteArraySpace.eval t ω)) = (fun _ => a)} =
      {ω | KM.restrictArray d (InfiniteArraySpace.eval t ω) = a} := by
    ext ω
    constructor
    · intro he
      exact congrFun he 0
    · intro he
      exact funext (fun _ => he)
  change processMeasure E {ω | (fun _ : Fin 1 =>
      KM.restrictArray d (InfiniteArraySpace.eval t ω)) = (fun _ => a)} =
    ENNReal.ofReal (DetStructures.fdd (BoundedAlternating.kernel E d)
      (DetStructures.delta (KM.packed d)) (fun _ : Fin 1 => t) (fun _ => a)) at h
  rw [he] at h
  simp only [DetStructures.Path.fdd_delta, Fin.prod_univ_zero, mul_one] at h
  have hB : MeasurableSet {b : KM.InfiniteState | KM.restrictArray d b = a} :=
    (InfiniteArrayDecode.measurable_restrictArray d) (measurableSet_singleton a)
  rw [fixedTimeLaw, Measure.map_apply (InfiniteArraySpace.measurable_eval t) hB]
  exact h.trans (AlternatingBoxComparison.kernel_eq_pushBlockMass E t ht (KM.packed d) a)

                                                                       
                                                                        
theorem fixedTimeLaw_packedLaw (E : Environment) (t : ℝ) (ht : 0 ≤ t) :
    KM.PackedLaw E.rates t (fixedTimeLaw E t) :=
  ⟨inferInstance, fixedTimeLaw_admissible E t, fixedTimeLaw_finite E t ht⟩

/-- The source existence-and-uniqueness target in the bounded-rate case. -/
theorem packedLawExistence (E : Environment) : KM.PackedLawExistence E.rates := by
  intro t ht
  refine ⟨fixedTimeLaw E t, fixedTimeLaw_packedLaw E t ht, ?_⟩
  intro μ hμ
  exact InfiniteArrayUniqueness.packedLaw_unique hμ (fixedTimeLaw_packedLaw E t ht)

#print axioms rationalLaw_ae_goodTrace
#print axioms processMeasure_probability
#print axioms processMeasure_fdd
#print axioms processMeasure_processLaw
#print axioms construction
#print axioms fixedTimeLaw_packedLaw
#print axioms packedLawExistence

end KM.InfiniteAlternating
