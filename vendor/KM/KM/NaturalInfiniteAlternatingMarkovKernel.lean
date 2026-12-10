module

public import KM.NaturalAlternatingMarkovKernel

/-! The natural infinite-array transition kernel is evaluated from the
constructed càdlàg process at every given starting array. Measurability
comes from its exact finite projections, whose state spaces are countable. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
namespace KM.NaturalInfiniteAlternatingMarkov
open NaturalInfiniteAlternating (fixedTimeLaw fixedTimeLaw_probability finiteLaw finitePrefix
  finitePrefix_measurable naturalHalfLine_of_admissible pathLaw pathLaw_map_prefix)

abbrev LiveArray := {a : InfiniteState // InfiniteAdmissible a}

/-- A measurable, total selection of the live carrier. Its exceptional
case is only used for histories whose current state is inadmissible. -/
def asLive (a : InfiniteState) : LiveArray :=
  if ha : InfiniteAdmissible a then ⟨a,ha⟩
  else ⟨InfiniteArraySpace.packedInfinite, InfiniteArraySpace.packedInfinite_admissible⟩

theorem asLive_of_admissible {a : InfiniteState} (ha : InfiniteAdmissible a) :
    asLive a = ⟨a,ha⟩ := by
  rw [asLive, dite_eq_left ha]

theorem asLive_measurable : Measurable asLive := by
  have he (a : InfiniteState) : (asLive a).val =
      if InfiniteAdmissible a then a else InfiniteArraySpace.packedInfinite := by
    unfold asLive
    split_ifs <;> rfl
  change Measurable (fun a => (⟨(asLive a).val,(asLive a).property⟩ : LiveArray))
  apply Measurable.subtype_mk
  simp only [he]
  exact measurable_id.ite InfiniteAlternating.measurableSet_infiniteAdmissible measurable_const

section

variable (R : Rates) (hL : R.lattice = .halfLine) (hA : AdmissibleRates R)

/-- The actual infinite transition law from an admissible array. -/
def transitionMeasure (t : ℝ≥0) (a : LiveArray) : Measure InfiniteState :=
  fixedTimeLaw R hL hA a.val a.property t

instance transitionMeasure_probability (t : ℝ≥0) (a : LiveArray) :
    IsProbabilityMeasure (transitionMeasure R hL hA t a) :=
  fixedTimeLaw_probability R hL hA a.val a.property t

theorem transitionMeasure_map_prefix (t : ℝ≥0) (a : LiveArray) (d : ℕ) :
    (transitionMeasure R hL hA t a).map (restrictArray d) =
      NaturalAlternatingMarkov.transitionMeasure R hA.1 hL (naturalHalfLine_of_admissible R hL hA)
        t (restrictArray d a.val) := by
  unfold transitionMeasure fixedTimeLaw
  rw [Measure.map_map (InfiniteArrayDecode.measurable_restrictArray d)
    (InfiniteArraySpace.measurable_eval t)]
  have he : restrictArray d ∘ InfiniteArraySpace.eval t = PathSpace.eval t ∘ finitePrefix d := rfl
  rw [he, ← Measure.map_map (PathSpace.measurable_eval t) (finitePrefix_measurable d), pathLaw_map_prefix,
    NaturalAlternatingMarkov.transitionMeasure_of_admissible R hA.1 hL
      (naturalHalfLine_of_admissible R hL hA) t (a.property d)]
  rfl

theorem transitionMeasure_measurable (t : ℝ≥0) : Measurable (transitionMeasure R hL hA t) := by
  let extend (b : InfiniteState) (_ : Unit) := b
  let collapse (v : Unit → InfiniteState) := v ()
  have hextend : Measurable extend := Measurable.of_eval fun _ => measurable_id
  have hcollapse : Measurable collapse := measurable_pi_apply _
  let lifted (a : LiveArray) := (transitionMeasure R hL hA t a).map extend
  have hprob (a : LiveArray) : IsProbabilityMeasure (lifted a) :=
    (Measure.isProbabilityMeasure_map_iff hextend.aemeasurable).mpr inferInstance
  have hlifted : Measurable lifted := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (InfiniteArrayUniqueness.observationCylinders_generate Unit)
      (InfiniteArrayUniqueness.observationCylinders_isPiSystem Unit)
    intro S hS
    obtain ⟨d,V,hV,rfl⟩ := hS
    let extendFinite (b : State d) (_ : Unit) := b
    let W := extendFinite ⁻¹' V
    have hW : MeasurableSet W := hV.preimage (Measurable.of_eval fun _ => measurable_id)
    let finite (b : State d) := NaturalAlternatingMarkov.transitionMeasure R hA.1 hL
      (naturalHalfLine_of_admissible R hL hA) t b
    have he (a : LiveArray) :
        lifted a (InfiniteArrayUniqueness.observationRestrict d ⁻¹' V) =
          finite (restrictArray d a.val) W := by
      change ((transitionMeasure R hL hA t a).map extend)
        (InfiniteArrayUniqueness.observationRestrict d ⁻¹' V) = _
      rw [Measure.map_apply hextend
        (hV.preimage (InfiniteArrayUniqueness.measurable_observationRestrict d)),
        show extend ⁻¹' (InfiniteArrayUniqueness.observationRestrict d ⁻¹' V) =
          restrictArray d ⁻¹' W from rfl,
        ← Measure.map_apply (InfiniteArrayDecode.measurable_restrictArray d) hW,
        transitionMeasure_map_prefix]
    simp only [he]
    exact ((Measure.measurable_coe hW).comp (measurable_of_countable finite)).comp
      ((InfiniteArrayDecode.measurable_restrictArray d).comp measurable_subtype_coe)
  have h := (Measure.measurable_map collapse hcollapse).comp hlifted
  have he : (fun μ => μ.map collapse) ∘ lifted = transitionMeasure R hL hA t := by
    funext a
    change ((transitionMeasure R hL hA t a).map extend).map collapse = _
    rw [Measure.map_map hcollapse hextend, show collapse ∘ extend = id from rfl, Measure.map_id]
  rwa [he] at h

/-- A Markov kernel on the admissible array carrier and the full target
array evaluation space. -/
def transitionKernel (t : ℝ≥0) : Kernel LiveArray InfiniteState :=
  ⟨transitionMeasure R hL hA t, transitionMeasure_measurable R hL hA t⟩

instance transitionKernel_markov (t : ℝ≥0) : IsMarkovKernel (transitionKernel R hL hA t) :=
  ⟨fun a => transitionMeasure_probability R hL hA t a⟩

end

#print axioms transitionMeasure_map_prefix
#print axioms transitionMeasure_measurable
#print axioms transitionKernel_markov

end KM.NaturalInfiniteAlternatingMarkov
