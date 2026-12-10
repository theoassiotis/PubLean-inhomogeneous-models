module

public import KM.Graphical.AdmissibleIndependentPaths
public import KM.Graphical.UnboundedKilledPaths
public import KM.BilateralKilledKarlinMcGregor

/-! Actual closed-horizon observations of signed independent rows and
shared rows, and their finite-driver limits, for both source parities and
lattices. The safe test uses literal live sites, excluding half-line −1. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace KM.Graphical.AdmissibleKilledLocalization
open InfiniteFlow IndependentFiniteLocality
open UnboundedKilledPaths (observation observation_iff measurableSet_observation chamberIntegers)

theorem chamber_valid {R : Rates} {n : ℕ} (x : Chamber R.lattice n) :
    validConfig R (chamberIntegers x) := ⟨x.property, fun i => (x.val i).property⟩

theorem chamber_eventually_boxed {R : Rates} {n : ℕ} (x : Chamber R.lattice n) :
    ∀ᶠ B : ℕ in atTop, ∀ i, chamberIntegers x i ∈ box B := by
  classical
  let C := Finset.univ.sup (fun i : Fin n => (chamberIntegers x i).natAbs)
  filter_upwards [eventually_ge_atTop C] with B hB i
  have h := (Finset.le_sup (f := fun i : Fin n => (chamberIntegers x i).natAbs)
    (Finset.mem_univ i)).trans hB
  simp only [box, Finset.mem_Icc]
  omega

theorem observation_congr_horizon {n : ℕ} (safe : (Fin n → ℤ) → Prop)
    (t : ℝ) (ht : 0 ≤ t) (y : Fin n → ℤ) {f g : Fin n → ℝ≥0 → ℤ}
    (h : ∀ s : ℝ≥0, (s : ℝ) ≤ t → ∀ i, f i s = g i s) :
    f ∈ observation safe t y ↔ g ∈ observation safe t y := by
  have he : (fun i => f i t.toNNReal) = (fun i => g i t.toNNReal) :=
    funext (h t.toNNReal (by simp [Real.coe_toNNReal _ ht]))
  have hq (q : ℚ) (h0 : 0 ≤ (q : ℝ)) (hqt : (q : ℝ) ≤ t) :
      (fun i => f i (q : ℝ).toNNReal) = (fun i => g i (q : ℝ).toNNReal) :=
    funext (h (q : ℝ).toNNReal (by simpa only [Real.coe_toNNReal _ h0]))
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [he]
  constructor <;> rintro ⟨h1,h2,h3⟩ <;> refine ⟨h1,h2,?_⟩
  · intro q h0 hqt
    rw [← hq q h0 hqt]
    exact h3 q h0 hqt
  · intro q h0 hqt
    rw [hq q h0 hqt]
    exact h3 q h0 hqt

/-- A common finite cutoff works simultaneously for all coordinates and
all observation times in the closed horizon. -/
theorem joint_stabilization {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Rates) {n : ℕ} (clock : Ω → Fin n → Sample)
    (hgood : ∀ᵐ ω ∂μ, ∀ i, NaturalNonnegativeFlow.NonnegativeGood A (clock ω i))
    (x : Fin n → ℤ) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂μ, ∀ᶠ B : ℕ in atTop,
      ∀ u : ℝ, 0 ≤ u → u ≤ t → ∀ i,
        finite A (box B) 0 u (x i) (clock ω i) = flow A 0 u (x i) (clock ω i) := by
  classical
  filter_upwards [hgood] with ω hω
  choose C hC using fun i => (hω i).2 0 le_rfl t ht (x i)
  filter_upwards [eventually_ge_atTop (Finset.univ.sup C)] with B hB u hu hut i
  exact (hC i B ((Finset.le_sup (Finset.mem_univ i)).trans hB) u hu hut).symm

theorem ae_independent_good (R : Rates) (hA : AdmissibleRates R) (dual : Bool) (n : ℕ) :
    ∀ᵐ ω ∂AdmissibleIndependentPaths.clockLaw R dual n,
      ∀ i, NaturalNonnegativeFlow.NonnegativeGood (activeRates R dual) (ω i) := by
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval (fun _ : Fin n => law (activeRates R dual)) i).quasiMeasurePreserving.ae
    (AdmissibleCoalescingLaw.ae_active_nonnegativeGood R hA dual)

/-- The closed-time endpoint event of the actual killed row. Measurable
representatives on evaluation paths come from rational observations. -/
def liveEndpointEvent (R : Rates) (dual : Bool) {n : ℕ}
    (x y : Chamber R.lattice n) (t : ℝ) : Set (AdmissibleIndependentPaths.Sample n) :=
  (fun ω i (u : ℝ≥0) => flow (activeRates R dual) 0 u (chamberIntegers x i) (ω i)) ⁻¹'
    observation (validConfig R) t (chamberIntegers y)

theorem measurableSet_liveEndpointEvent (R : Rates) (dual : Bool) {n : ℕ}
    (x y : Chamber R.lattice n) (t : ℝ) : MeasurableSet (liveEndpointEvent R dual x y t) := by
  apply (Measurable.of_eval fun i => Measurable.of_eval fun (u : ℝ≥0) =>
    (flow_measurable (activeRates R dual) 0 u (chamberIntegers x i)).comp
      (measurable_pi_apply i)) (measurableSet_observation _ _ _)

theorem ae_liveEndpointEvent_iff (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x y : Chamber R.lattice n) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂AdmissibleIndependentPaths.clockLaw R dual n,
      ω ∈ liveEndpointEvent R dual x y t ↔
        AdmissibleIndependentPaths.process R dual (chamberIntegers x) t ω = chamberIntegers y ∧
        ∀ u, 0 ≤ u → u ≤ t →
          validConfig R (AdmissibleIndependentPaths.process R dual (chamberIntegers x) u ω) := by
  filter_upwards [AdmissibleIndependentPaths.ae_process_cadlag R hA dual (chamberIntegers x)]
    with ω hω
  exact observation_iff _ _ hω.isRightContinuous t ht _

theorem independent_liveEndpoint_tendsto (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x y : Chamber R.lattice n) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun B : ℕ => ((AdmissibleIndependentPaths.clockLaw R dual n).map
      (paths (activeRates R dual) (box B) (chamberIntegers x)))
        (observation (validConfig R) t (chamberIntegers y))) atTop
      (𝓝 (AdmissibleIndependentPaths.clockLaw R dual n (liveEndpointEvent R dual x y t))) := by
  let A := activeRates R dual
  let obs := observation (validConfig R) t (chamberIntegers y)
  let E : ℕ → Set (AdmissibleIndependentPaths.Sample n) :=
    fun B => paths A (box B) (chamberIntegers x) ⁻¹' obs
  have hE (B : ℕ) : MeasurableSet (E B) :=
    paths_measurable A _ _ (measurableSet_observation _ _ _)
  have hae : ∀ᵐ ω ∂AdmissibleIndependentPaths.clockLaw R dual n,
      ∀ᶠ B in atTop, ω ∈ E B ↔ ω ∈ liveEndpointEvent R dual x y t := by
    filter_upwards [joint_stabilization A (fun ω i => ω i) (ae_independent_good R hA dual n)
      (chamberIntegers x) t ht] with ω hω
    filter_upwards [hω] with B hB
    exact observation_congr_horizon _ t ht _ (fun u hu i => hB u u.coe_nonneg hu i)
  have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (measurableSet_liveEndpointEvent R dual x y t) hE hae
  convert hlim using 1
  funext B
  exact Measure.map_apply (paths_measurable A _ _) (measurableSet_observation _ _ _)

/-- The corresponding shared finite endpoint limit, with all coordinates
driven by the same sample. -/
theorem shared_endpoint_tendsto (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x y : Chamber R.lattice n) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun B : ℕ => law (activeRates R dual)
      {ω | (fun i => finite (activeRates R dual) (box B) 0 t (chamberIntegers x i) ω) =
        chamberIntegers y}) atTop
      (𝓝 (law (activeRates R dual)
        {ω | (fun i => flow (activeRates R dual) 0 t (chamberIntegers x i) ω) =
          chamberIntegers y})) := by
  let A := activeRates R dual
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
  · exact measurableSet_eq_fun
      (Measurable.of_eval (fun i => flow_measurable A 0 t (chamberIntegers x i))) measurable_const
  · intro B
    exact measurableSet_eq_fun
      (Measurable.of_eval (fun i => finite_measurable A (box B) 0 t (chamberIntegers x i)))
      measurable_const
  · have hg : ∀ᵐ ω ∂law A, ∀ _ : Fin n, NaturalNonnegativeFlow.NonnegativeGood A ω := by
      filter_upwards [AdmissibleCoalescingLaw.ae_active_nonnegativeGood R hA dual] with ω hω _
      exact hω
    filter_upwards [joint_stabilization A (fun ω (_ : Fin n) => ω) hg
      (chamberIntegers x) t ht] with ω hω
    filter_upwards [hω] with B hB
    exact Iff.of_eq (congrArg (fun row => row = chamberIntegers y) (funext (hB t ht le_rfl)))

theorem finiteKilled_tendsto_det (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x y : Chamber R.lattice n) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun B : ℕ => ENNReal.ofReal (finiteKilled R dual B t x y))
      atTop (𝓝 (ENNReal.ofReal (kmDet R dual t x y))) := by
  apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
  cases hL : R.lattice with
  | halfLine => exact UnboundedKarlinMcGregor.finiteKilled_tendsto hA.1 hL dual n t ht x y
  | bilateral =>
    exact BilateralKilledKarlinMcGregor.finiteKilled_tendsto hA.1 hL
      (by simpa only [hL] using hA.2) dual n t ht x y

end KM.Graphical.AdmissibleKilledLocalization
