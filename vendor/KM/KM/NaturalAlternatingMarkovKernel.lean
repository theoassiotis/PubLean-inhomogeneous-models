module

public import KM.NaturalAlternatingMarkov
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! The deterministic-cut Markov law for arbitrary measurable subsets of
the finite-depth array state space. On observed admissible states the
conditional transition is exactly the original minimal push-block mass. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
namespace KM.NaturalAlternatingMarkov
open NaturalAlternatingHorizon (LiveState globalLaw globalLaw_ae_admissible
  evaluateHorizon evaluateHorizon_measurable)

section

variable (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)

/-- Actual endpoint measure on admissible states, extended measurably by a
point mass at any formally possible inadmissible input. -/
def transitionMeasure {d : ℕ} (t : ℝ≥0) (a : State d) : Measure (State d) :=
  if ha : Admissible a then
    (globalLaw R hR hL hN ⟨a,ha⟩).map (PathSpace.eval t)
  else Measure.dirac a

theorem transitionMeasure_of_admissible {d : ℕ} (t : ℝ≥0) {a : State d} (ha : Admissible a) :
    transitionMeasure R hR hL hN t a =
      (globalLaw R hR hL hN (⟨a,ha⟩ : LiveState d)).map (PathSpace.eval t) := by
  rw [transitionMeasure, dite_eq_left ha]

instance transitionMeasure_probability {d : ℕ} (t : ℝ≥0) (a : State d) :
    IsProbabilityMeasure (transitionMeasure R hR hL hN t a) := by
  unfold transitionMeasure
  split_ifs
  · exact (Measure.isProbabilityMeasure_map_iff (PathSpace.measurable_eval t).aemeasurable).mpr
      inferInstance
  · infer_instance

theorem transitionMeasure_singleton {d : ℕ} (t : ℝ≥0) {a : State d}
    (ha : Admissible a) (b : State d) :
    transitionMeasure R hR hL hN t a {b} = pushBlockMass R t a b := by
  rw [transitionMeasure_of_admissible R hR hL hN t ha,
    Measure.map_apply (PathSpace.measurable_eval t) (measurableSet_singleton b)]
  exact globalLaw_endpoint R hR hL hN ⟨a,ha⟩ t b

def transitionKernel {d : ℕ} (t : ℝ≥0) : Kernel (State d) (State d) :=
  ⟨transitionMeasure R hR hL hN t, measurable_of_countable _⟩

instance transitionKernel_markov {d : ℕ} (t : ℝ≥0) :
    IsMarkovKernel (transitionKernel R hR hL hN (d := d) t) :=
  ⟨fun a => transitionMeasure_probability R hR hL hN t a⟩

end

/-- The value at the right endpoint of the closed history. -/
def current {d : ℕ} (s : ℝ≥0) (v : Past d s) : State d :=
  v ⟨s, s.2, le_rfl⟩

theorem current_measurable {d : ℕ} (s : ℝ≥0) : Measurable (current (d := d) s) :=
  measurable_pi_apply _

@[simp] theorem current_evaluateHorizon {d : ℕ} (s : ℝ≥0) (f : PathSpace.Space (State d)) :
    current s (evaluateHorizon s f) = PathSpace.eval s f := rfl

section

variable (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)

private theorem past_endpoint_partition {d : ℕ} (μ : Measure (PathSpace.Space (State d)))
    (s t : ℝ≥0) (C : Set (Past d s)) (hC : MeasurableSet C) (b : State d) :
    μ {f | evaluateHorizon s f ∈ C ∧ PathSpace.eval ((s : ℝ)+t) f = b} =
      ∑' z : State d, μ {f | evaluateHorizon s f ∈ C ∧ PathSpace.eval s f = z ∧
        PathSpace.eval ((s : ℝ)+t) f = b} := by
  let A (z : State d) : Set (PathSpace.Space (State d)) :=
    {f | evaluateHorizon s f ∈ C ∧ PathSpace.eval s f = z ∧ PathSpace.eval ((s : ℝ)+t) f = b}
  have hA (z : State d) : MeasurableSet (A z) :=
    (hC.preimage (evaluateHorizon_measurable s)).inter
      ((measurableSet_eq_fun (PathSpace.measurable_eval s) measurable_const).inter
        (measurableSet_eq_fun (PathSpace.measurable_eval ((s : ℝ)+t)) measurable_const))
  have hd : Pairwise (fun z w => Disjoint (A z) (A w)) := by
    intro z w hzw
    apply disjoint_left.mpr
    intro f hf hg
    exact hzw (hf.2.1.symm.trans hg.2.1)
  have he : {f | evaluateHorizon s f ∈ C ∧ PathSpace.eval ((s : ℝ)+t) f = b} = ⋃ z, A z := by
    ext f
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun hf => ⟨PathSpace.eval s f,hf.1,rfl,hf.2⟩,
      fun ⟨_,hf⟩ => ⟨hf.1,hf.2.2⟩⟩
  rw [he, measure_iUnion hd hA]

private theorem restricted_future_singleton {d : ℕ} (x : LiveState d)
    (s t : ℝ≥0) (C : Set (Past d s)) (hC : MeasurableSet C) (b : State d) :
    globalLaw R hR hL hN x {f | evaluateHorizon s f ∈ C ∧ PathSpace.eval ((s : ℝ)+t) f = b} =
      ∫⁻ f in evaluateHorizon s ⁻¹' C,
        transitionMeasure R hR hL hN t (PathSpace.eval s f) {b} ∂globalLaw R hR hL hN x := by
  rw [past_endpoint_partition _ s t C hC b]
  let μ := globalLaw R hR hL hN x
  let B := evaluateHorizon (d := d) s ⁻¹' C
  let φ (z : State d) := transitionMeasure R hR hL hN t z {b}
  change _ = ∫⁻ f, φ (PathSpace.eval s f) ∂μ.restrict B
  rw [← lintegral_map (measurable_of_countable φ) (PathSpace.measurable_eval s),
    lintegral_countable']
  apply tsum_congr
  intro z
  rw [full_past_endpoint R hR hL hN x s t z b C hC,
    Measure.map_apply (PathSpace.measurable_eval s) (measurableSet_singleton z),
    Measure.restrict_apply ((measurableSet_singleton z).preimage (PathSpace.measurable_eval s))]
  have he : PathSpace.eval s ⁻¹' {z} ∩ B =
      {f | evaluateHorizon s f ∈ C ∧ PathSpace.eval s f = z} := by
    ext f
    simp only [B, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, and_comm]
  rw [he, mul_comm]
  change pushBlockMass R t z b * μ {f | evaluateHorizon s f ∈ C ∧ PathSpace.eval s f = z} =
    transitionMeasure R hR hL hN t z {b} * μ {f | evaluateHorizon s f ∈ C ∧ PathSpace.eval s f = z}
  by_cases hz : Admissible z
  · rw [transitionMeasure_singleton R hR hL hN t hz]
  · have hm : μ {f | PathSpace.eval s f = z} = 0 := by
      exact (globalLaw_endpoint R hR hL hN x s z).trans
        (pushBlockMass_zero_of_not_admissible R hR hL hN x s z hz)
    have hzero : μ {f | evaluateHorizon s f ∈ C ∧ PathSpace.eval s f = z} = 0 :=
      measure_mono_null (fun _ hf => hf.2) hm
    simp only [hzero, mul_zero]

/-- For arbitrary measurable observations of the complete past and the
future state, the conditional transition is the push-block transition
measure from the current state. -/
theorem full_past_transition {d : ℕ} (x : LiveState d) (s t : ℝ≥0)
    (C : Set (Past d s)) (hC : MeasurableSet C) (B : Set (State d)) (hB : MeasurableSet B) :
    globalLaw R hR hL hN x {f | evaluateHorizon s f ∈ C ∧ PathSpace.eval ((s : ℝ)+t) f ∈ B} =
      ∫⁻ v in C, transitionMeasure R hR hL hN t (current s v) B
        ∂(globalLaw R hR hL hN x).map (evaluateHorizon s) := by
  let μ := globalLaw R hR hL hN x
  let T := (s : ℝ)+t
  let hist := evaluateHorizon (d := d) s
  have hh : Measurable hist := evaluateHorizon_measurable s
  let restart (f : PathSpace.Space (State d)) :=
    transitionMeasure R hR hL hN t (PathSpace.eval s f)
  have hm : Measurable restart :=
    (measurable_of_countable (transitionMeasure R hR hL hN t)).comp (PathSpace.measurable_eval s)
  have he : (μ.restrict (hist ⁻¹' C)).map (PathSpace.eval T) =
      (μ.restrict (hist ⁻¹' C)).bind restart := by
    apply Measure.ext_of_singleton
    intro b
    rw [Measure.map_apply (PathSpace.measurable_eval T) (measurableSet_singleton b),
      Measure.restrict_apply ((measurableSet_singleton b).preimage (PathSpace.measurable_eval T)),
      Measure.bind_apply (measurableSet_singleton b) hm.aemeasurable]
    have hset : PathSpace.eval T ⁻¹' {b} ∩ hist ⁻¹' C =
        {f | evaluateHorizon s f ∈ C ∧ PathSpace.eval ((s : ℝ)+t) f = b} := by
      ext f
      simp only [hist, T, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, and_comm]
    rw [hset]
    exact restricted_future_singleton R hR hL hN x s t C hC b
  have h := congrArg (fun ν : Measure (State d) => ν B) he
  rw [Measure.map_apply (PathSpace.measurable_eval T) hB,
    Measure.restrict_apply (hB.preimage (PathSpace.measurable_eval T)),
    Measure.bind_apply hB hm.aemeasurable] at h
  have hset : PathSpace.eval T ⁻¹' B ∩ hist ⁻¹' C =
      {f | evaluateHorizon s f ∈ C ∧ PathSpace.eval ((s : ℝ)+t) f ∈ B} := by
    ext f
    simp only [hist, T, mem_inter_iff, mem_preimage, mem_ofPred_eq, and_comm]
  rw [hset] at h
  have hφ : Measurable (fun v : Past d s => transitionMeasure R hR hL hN t (current s v) B) :=
    (measurable_of_countable (fun a : State d => transitionMeasure R hR hL hN t a B)).comp
      (current_measurable s)
  rw [Measure.restrict_map hh hC, lintegral_map hφ hh]
  exact h

/-- Joint law of the entire closed past and one future observation. -/
theorem full_past_joint {d : ℕ} (x : LiveState d) (s t : ℝ≥0) :
    (globalLaw R hR hL hN x).map
      (fun f => (evaluateHorizon s f, PathSpace.eval ((s : ℝ)+t) f)) =
      ((globalLaw R hR hL hN x).map (evaluateHorizon s)).compProd
        ((transitionKernel R hR hL hN t).comap (current s) (current_measurable s)) := by
  let F (f : PathSpace.Space (State d)) :=
    (evaluateHorizon s f, PathSpace.eval ((s : ℝ)+t) f)
  have hF : Measurable F :=
    (evaluateHorizon_measurable s).prodMk (PathSpace.measurable_eval ((s : ℝ)+t))
  change (globalLaw R hR hL hN x).map F = _
  have : IsProbabilityMeasure ((globalLaw R hR hL hN x).map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  apply ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod
  · rintro _ ⟨C,hC,B,hB,rfl⟩
    change MeasurableSet C at hC
    change MeasurableSet B at hB
    rw [Measure.map_apply hF (hC.prod hB), Measure.compProd_apply_prod hC hB]
    exact full_past_transition R hR hL hN x s t C hC B hB
  · rw [Measure.map_apply hF MeasurableSet.univ, preimage_univ, Measure.compProd_apply_univ,
      Measure.map_apply (evaluateHorizon_measurable s) MeasurableSet.univ, preimage_univ]

end

#print axioms transitionMeasure_singleton
#print axioms full_past_transition
#print axioms full_past_joint

end KM.NaturalAlternatingMarkov
