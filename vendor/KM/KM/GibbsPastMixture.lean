module

public import KM.GibbsPastFiltering

/-! The conditional links for the actual two-level laws persist under an
arbitrary initial top distribution. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal
namespace KM.GibbsFiltering

open BlockKernels Graphical.BlockDoobProjection Graphical.BlockDoobPathHistory
open AdmissibleDoobHorizon (Eigenfunction)

def linkedPathMixture {X Ω : Type*} [MeasurableSpace Ω] (p : PMF X)
    (μ : X → Measure Ω) : Measure Ω :=
  Measure.sum (fun x => p x • μ x)

theorem linkedPathMixture_probability {X Ω : Type*} [MeasurableSpace Ω]
    (p : PMF X) (μ : X → Measure Ω) (hμ : ∀ x, IsProbabilityMeasure (μ x)) :
    IsProbabilityMeasure (linkedPathMixture p μ) := by
  constructor
  rw [linkedPathMixture, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [Measure.smul_apply, smul_eq_mul, (hμ _).measure_univ, mul_one]
  exact p.tsum_coe

private theorem linkedPathMixture_filter {Ω A X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Option A)] [MeasurableSpace (Option X)]
    [MeasurableSingletonClass (Option A)] [MeasurableSingletonClass (Option X)]
    [Countable A] [Countable X] (p : PMF X) (μ : X → Measure Ω)
    (π : A → X) (u : ℝ≥0 → Ω → Option A) (hu : ∀ t, Measurable (u t))
    (T : ℝ≥0) (b : A) (C : Set (UpperPast X T)) (hC : MeasurableSet C)
    (l : ℝ≥0∞)
    (h : ∀ x, μ x {f | observedPast π u T f ∈ C ∧ u T f = some b} =
      l * μ x {f | observedPast π u T f ∈ C ∧ (u T f).map π = some (π b)}) :
    linkedPathMixture p μ {f | observedPast π u T f ∈ C ∧ u T f = some b} =
      l * linkedPathMixture p μ {f | observedPast π u T f ∈ C ∧ (u T f).map π = some (π b)} := by
  have ho := measurable_observedPast π u hu T
  have hM : MeasurableSet {f | observedPast π u T f ∈ C ∧ u T f = some b} :=
    (ho hC).inter (measurableSet_eq_fun (hu T) measurable_const)
  have hp : Measurable (fun f => (u T f).map π) :=
    (measurable_of_countable (Option.map π)).comp (hu T)
  have hN : MeasurableSet {f | observedPast π u T f ∈ C ∧ (u T f).map π = some (π b)} :=
    (ho hC).inter (measurableSet_eq_fun hp measurable_const)
  rw [linkedPathMixture, Measure.sum_apply _ hM, Measure.sum_apply _ hN]
  simp only [Measure.smul_apply, smul_eq_mul, h]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro x
  ac_rfl

theorem upward_full_observed_past_mixture (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c)
    (p : PMF (Chamber R.lattice (n+1))) (T : ℝ≥0) (b : UpState R n)
    (C : Set (UpperPast (Chamber R.lattice (n+1)) T)) (hC : MeasurableSet C) :
    linkedPathMixture p (upLinkedPathLaw R hA he)
      {f | observedPast UpState.x evaluate T f ∈ C ∧ evaluate T f = some b} =
      ENNReal.ofReal (upLink R h b.x b) * linkedPathMixture p (upLinkedPathLaw R hA he)
        {f | observedPast UpState.x evaluate T f ∈ C ∧ (evaluate T f).map UpState.x = some b.x} :=
  linkedPathMixture_filter p (upLinkedPathLaw R hA he) UpState.x evaluate
    (fun _ => PathSpace.measurable_eval _) T b C hC _
    (fun x => upward_full_observed_past R hA he x T b C hC)

theorem equalSize_full_observed_past_mixture (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c)
    (hf : SameLiftFinite R h) (p : PMF (Chamber R.lattice n)) (T : ℝ≥0) (b : SameState R n)
    (C : Set (UpperPast (Chamber R.lattice n) T)) (hC : MeasurableSet C) :
    linkedPathMixture p (sameLinkedPathLaw R hA he)
      {f | observedPast SameState.x evaluate T f ∈ C ∧ evaluate T f = some b} =
      ENNReal.ofReal (sameLink R h b.x b) * linkedPathMixture p (sameLinkedPathLaw R hA he)
        {f | observedPast SameState.x evaluate T f ∈ C ∧ (evaluate T f).map SameState.x = some b.x} :=
  linkedPathMixture_filter p (sameLinkedPathLaw R hA he) SameState.x evaluate
    (fun _ => PathSpace.measurable_eval _) T b C hC _
    (fun x => equalSize_full_observed_past R hA he hf x T b C hC)

end KM.GibbsFiltering
