module
public import KM.Graphical.NaturalSiegmundDuality
public import KM.Graphical.NaturalNonnegativeFlow
public import KM.Graphical.BilateralSiegmundDuality
/-! Spatial properness of actual natural graphical maps on one common
sample event for every nonnegative real starting time. Actual endpoint tails
vanish, probability duality excludes bounded spatial maps at integer horizons,
and actual composition transports this to every real interval. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
namespace KM.Graphical.NaturalProperFlow
open InfiniteFlow NaturalNonnegativeFlow

theorem upper_tail_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℤ) (hX : Measurable X) :
    Tendsto (fun n : ℕ => μ {ω | (n : ℤ) ≤ X ω}) atTop (𝓝 0) := by
  have hm (n : ℕ) : MeasurableSet {ω | (n : ℤ) ≤ X ω} := hX measurableSet_Ici
  have ha : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      ω ∈ {ω | (n : ℤ) ≤ X ω} ↔ ω ∈ (∅ : Set Ω) := by
    apply ae_of_all
    intro ω
    obtain ⟨N,hN⟩ := exists_nat_gt (X ω)
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [mem_empty_iff_false,iff_false]
    omega
  simpa only [measure_empty] using
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty hm ha

theorem lower_tail_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℤ) (hX : Measurable X) :
    Tendsto (fun n : ℕ => μ {ω | X ω < -(n : ℤ)}) atTop (𝓝 0) := by
  have hm (n : ℕ) : MeasurableSet {ω | X ω < -(n : ℤ)} := hX measurableSet_Iio
  have ha : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      ω ∈ {ω | X ω < -(n : ℤ)} ↔ ω ∈ (∅ : Set Ω) := by
    apply ae_of_all
    intro ω
    obtain ⟨N,hN⟩ := exists_nat_gt (-X ω)
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [mem_empty_iff_false,iff_false]
    omega
  simpa only [measure_empty] using
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty hm ha

def IntegerHorizonUpper (R : Rates) (ω : Sample) : Prop :=
  ∀ K : ℕ, ∀ y : ℤ, ∃ x : ℤ, y < flow R 0 K x ω

def IntegerHorizonLower (R : Rates) (ω : Sample) : Prop :=
  ∀ K : ℕ, ∀ y : ℤ, ∃ x : ℤ, flow R 0 K x ω ≤ y

/-- The actual forward map is proper at both spatial infinities, in the
precise cut sense needed for its attained integer inverse. -/
def ProperGood (R : Rates) (ω : Sample) : Prop := NonnegativeGood R ω ∧
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ y : ℤ,
    (∃ x : ℤ, flow R s t x ω ≤ y) ∧ (∃ x : ℤ, y < flow R s t x ω)

/-- Integer-horizon upper cofinality propagates to every nonnegative real
interval by actual composition and order preservation. -/
theorem upper_all_starts {R : Rates} {ω : Sample} (hg : NonnegativeGood R ω)
    (hu : IntegerHorizonUpper R ω) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y : ℤ) :
    ∃ x : ℤ, y < flow R s t x ω := by
  obtain ⟨K,hK⟩ := exists_nat_gt t
  obtain ⟨x,hx⟩ := hu K (flow R t K y ω)
  refine ⟨flow R 0 s x ω,?_⟩
  by_contra h
  have hb := flow_monotone hg t (hs.trans hst) K (not_lt.mp h)
  have hcomp0 := flow_comp hg (s := 0) (u := s) (t := K) le_rfl hs (hst.trans hK.le) x
  have hcomp1 := flow_comp hg hs hst hK.le (flow R 0 s x ω)
  change flow R t K (flow R s t (flow R 0 s x ω) ω) ω ≤ flow R t K y ω at hb
  rw [← hcomp1,← hcomp0] at hb
  exact not_lt_of_ge hb hx

theorem lower_all_starts {R : Rates} {ω : Sample} (hg : NonnegativeGood R ω)
    (hl : IntegerHorizonLower R ω) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y : ℤ) :
    ∃ x : ℤ, flow R s t x ω ≤ y := by
  obtain ⟨K,hK⟩ := exists_nat_gt t
  obtain ⟨x,hx⟩ := hl K (flow R t K y ω-1)
  refine ⟨flow R 0 s x ω,?_⟩
  by_contra h
  have hb := flow_monotone hg t (hs.trans hst) K (le_of_lt (not_le.mp h))
  have hcomp0 := flow_comp hg (s := 0) (u := s) (t := K) le_rfl hs (hst.trans hK.le) x
  have hcomp1 := flow_comp hg hs hst hK.le (flow R 0 s x ω)
  change flow R t K y ω ≤ flow R t K (flow R s t (flow R 0 s x ω) ω) ω at hb
  rw [← hcomp1,← hcomp0] at hb
  omega

theorem properGood_of_integerHorizons {R : Rates} {ω : Sample} (hg : NonnegativeGood R ω)
    (hu : IntegerHorizonUpper R ω) (hl : IntegerHorizonLower R ω) : ProperGood R ω :=
  ⟨hg,fun s t hs hst y => ⟨lower_all_starts hg hl s t hs hst y,upper_all_starts hg hu s t hs hst y⟩⟩

/-- Probability duality and the genuine finite dual endpoint force actual
source maps at each fixed horizon to exceed each fixed natural cut. -/
theorem ae_halfLine_upper (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    (hN : NaturalHalfLine R) (K m : ℕ) :
    ∀ᵐ ω ∂law R, ∃ n : ℕ, (m : ℤ) < flow R 0 K n ω := by
  let E : Set Sample := {ω | ∀ n : ℕ, flow R 0 K n ω ≤ (m : ℤ)}
  have he (n : ℕ) : law R E ≤
      law (dualRates R) {ω | (n : ℤ) ≤ flow (dualRates R) 0 K m ω} := by
    rw [← NaturalSiegmundDuality.probability_duality R hR hL hN K (Nat.cast_nonneg K) n m]
    exact measure_mono (fun ω hω => hω n)
  have hzero : law R E=0 := by
    apply le_antisymm _ zero_le
    exact ge_of_tendsto
      (upper_tail_tendsto_zero (law (dualRates R)) (flow (dualRates R) 0 K m) (flow_measurable _ _ _ _))
      (Eventually.of_forall he)
  rw [ae_iff]
  simpa only [not_exists,not_lt,E] using hzero

theorem ae_halfLine_integerUpper (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    (hN : NaturalHalfLine R) : ∀ᵐ ω ∂law R, IntegerHorizonUpper R ω := by
  have ha := ae_all_iff.mpr fun K : ℕ => ae_all_iff.mpr fun m : ℕ => ae_halfLine_upper R hR hL hN K m
  filter_upwards [ha] with ω hω K y
  obtain ⟨n,hn⟩ := hω K y.natAbs
  exact ⟨n,lt_of_le_of_lt Int.le_natAbs hn⟩

/-- Half-line lower cuts always contain a frozen negative initial site. -/
theorem halfLine_lower (R : Rates) (hL : R.lattice=.halfLine) (ω : Sample) : IntegerHorizonLower R ω := by
  intro K y
  refine ⟨min y (-1),?_⟩
  rw [flow_negative_fixed R hL ω 0 K (min y (-1)) (by have := min_le_right y (-1); omega)]
  exact min_le_left _ _

/-- One common probability-one event gives both proper spatial directions
for every nonnegative real interval of the actual natural half-line flow. -/
theorem ae_halfLine_properGood (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    (hN : NaturalHalfLine R) : ∀ᵐ ω ∂law R, ProperGood R ω := by
  filter_upwards [ae_nonnegativeGood R hR hL hN,ae_halfLine_integerUpper R hR hL hN] with ω hg hu
  exact properGood_of_integerHorizons hg hu (halfLine_lower R hL ω)

theorem ae_bilateral_upper (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (hN : NaturalBilateral R) (K : ℕ) (y : ℤ) :
    ∀ᵐ ω ∂law R, ∃ n : ℕ, y < flow R 0 K n ω := by
  let E : Set Sample := {ω | ∀ n : ℕ, flow R 0 K n ω ≤ y}
  have he (n : ℕ) : law R E ≤ law (dualRates R) {ω | (n : ℤ) ≤ flow (dualRates R) 0 K y ω} := by
    rw [← BilateralSiegmundDuality.probability_duality R hR hL hN K (Nat.cast_nonneg K) n y]
    exact measure_mono (fun ω hω => hω n)
  have hzero : law R E=0 := by
    apply le_antisymm _ zero_le
    exact ge_of_tendsto
      (upper_tail_tendsto_zero (law (dualRates R)) (flow (dualRates R) 0 K y) (flow_measurable _ _ _ _))
      (Eventually.of_forall he)
  rw [ae_iff]
  simpa only [not_exists,not_lt,E] using hzero

/-- The complement of signed probability duality supplies the lower tail;
no conservation of a separately specified source kernel is presumed. -/
theorem bilateral_complement_duality (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (hN : NaturalBilateral R) (t : ℝ) (ht : 0 ≤ t) (x y : ℤ) :
    law R {ω | y < flow R 0 t x ω}=law (dualRates R) {ω | flow (dualRates R) 0 t y ω < x} := by
  have h := BilateralSiegmundDuality.probability_duality R hR hL hN t ht x y
  have hO : {ω | y < flow R 0 t x ω}={ω | flow R 0 t x ω ≤ y}ᶜ := by ext ω; simp
  have hD : {ω | flow (dualRates R) 0 t y ω < x}={ω | x ≤ flow (dualRates R) 0 t y ω}ᶜ := by ext ω; simp
  have hOm : MeasurableSet {ω | flow R 0 t x ω ≤ y} := measurableSet_le (flow_measurable _ _ _ _) measurable_const
  have hDm : MeasurableSet {ω | x ≤ flow (dualRates R) 0 t y ω} := measurableSet_le measurable_const (flow_measurable _ _ _ _)
  rw [hO,hD,measure_compl hOm (measure_ne_top _ _),
    measure_compl hDm (measure_ne_top _ _),
    measure_univ,measure_univ,h]

theorem ae_bilateral_lower (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (hN : NaturalBilateral R) (K : ℕ) (y : ℤ) :
    ∀ᵐ ω ∂law R, ∃ n : ℕ, flow R 0 K (-(n : ℤ)) ω ≤ y := by
  let E : Set Sample := {ω | ∀ n : ℕ, y < flow R 0 K (-(n : ℤ)) ω}
  have he (n : ℕ) : law R E ≤ law (dualRates R) {ω | flow (dualRates R) 0 K y ω < -(n : ℤ)} := by
    rw [← bilateral_complement_duality R hR hL hN K (Nat.cast_nonneg K) (-(n : ℤ)) y]
    exact measure_mono (fun ω hω => hω n)
  have hzero : law R E=0 := by
    apply le_antisymm _ zero_le
    exact ge_of_tendsto
      (lower_tail_tendsto_zero (law (dualRates R)) (flow (dualRates R) 0 K y) (flow_measurable _ _ _ _))
      (Eventually.of_forall he)
  rw [ae_iff]
  simpa only [not_exists,not_le,E] using hzero

/-- Both signed endpoint directions hold simultaneously at every integer
horizon and integer cut. These are countably many probability-one facts. -/
theorem ae_bilateral_integerHorizons (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (hN : NaturalBilateral R) : ∀ᵐ ω ∂law R, IntegerHorizonUpper R ω ∧ IntegerHorizonLower R ω := by
  have hU := ae_all_iff.mpr fun K : ℕ => ae_all_iff.mpr fun y : ℤ => ae_bilateral_upper R hR hL hN K y
  have hD := ae_all_iff.mpr fun K : ℕ => ae_all_iff.mpr fun y : ℤ => ae_bilateral_lower R hR hL hN K y
  filter_upwards [hU,hD] with ω hu hd
  exact ⟨fun K y => by obtain ⟨n,hn⟩ := hu K y; exact ⟨n,hn⟩,
    fun K y => by obtain ⟨n,hn⟩ := hd K y; exact ⟨-(n : ℤ),hn⟩⟩

theorem ae_bilateral_properGood (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.bilateral)
    (hN : NaturalBilateral R) : ∀ᵐ ω ∂law R, ProperGood R ω := by
  filter_upwards [BilateralGraphicalStabilization.ae_nonnegativeGood R hR hL hN,
    ae_bilateral_integerHorizons R hR hL hN] with ω hg hω
  exact properGood_of_integerHorizons hg hω.1 hω.2

/-- The exact admissibility predicate supplies common-event spatial
properness on both source lattices, with all real nonnegative starts. -/
theorem ae_admissible_properGood (R : Rates) (hA : AdmissibleRates R) : ∀ᵐ ω ∂law R, ProperGood R ω := by
  cases hL : R.lattice with
  | halfLine =>
    exact ae_halfLine_properGood R hA.1 hL (by simpa only [hL] using hA.2)
  | bilateral =>
    exact ae_bilateral_properGood R hA.1 hL (by simpa only [hL] using hA.2)

#print axioms upper_all_starts
#print axioms ae_halfLine_integerUpper
#print axioms ae_halfLine_properGood
#print axioms bilateral_complement_duality
#print axioms ae_bilateral_properGood
#print axioms ae_admissible_properGood
end KM.Graphical.NaturalProperFlow
