module
public import KM.Graphical.NaturalGraphicalFDD
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Actual independent birth-death graphical paths for positive natural
reflecting half-line rates. Independence is supplied by the finite product
of separate complete clock fields, not by a coalescing common-clock flow.

The construction uses the Mathlib product-measure identities.
`Measure.pi_pi` and `iIndepFun_pi` receive the actual graphical coordinate
probability measures and proved measurable full-path maps. The exact joint
FDD multiplies the proved natural-rate one-particle source-kernel histories.
The graphical coordinate paths use separate clock fields. Discrete càdlàg
right continuity and rational density prove
the all-real-times survival equivalence, retaining the horizon endpoint.
The killed measure has an actual restriction/map body and a proved total
mass bound; no killed-kernel or hitting-time identification is assumed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology
namespace KM.Graphical.NaturalIndependentPaths

abbrev Sample (N : ℕ) := Fin N → Graphical.Sample

/-- Actual independent product of N full graphical clock fields. -/
def law (R : Rates) (N : ℕ) : Measure (Sample N) := Measure.pi (fun _ : Fin N => Graphical.law R)

instance law_probability (R : Rates) (N : ℕ) : IsProbabilityMeasure (law R N) := by
  unfold law
  infer_instance

/-- Coordinate i uses its own full clock-field sample. -/
def process (R : Rates) {N : ℕ} (x : Fin N → ℕ) (t : ℝ) (ω : Sample N) (i : Fin N) : ℤ :=
  InfiniteFlow.flow R 0 t (x i) (ω i)

theorem process_measurable (R : Rates) {N : ℕ} (x : Fin N → ℕ) (t : ℝ) :
    Measurable (process R x t) :=
  Measurable.of_eval fun i => (InfiniteFlow.flow_measurable R 0 t (x i)).comp (measurable_pi_apply i)

/-- Actual coordinate evaluation path on nonnegative time. -/
def coordinatePath (R : Rates) {N : ℕ} (x : Fin N → ℕ) (i : Fin N) (ω : Sample N) : ℝ≥0 → ℤ :=
  NaturalGraphicalFDD.pathMap R (x i) (ω i)

theorem coordinatePath_measurable (R : Rates) {N : ℕ} (x : Fin N → ℕ) (i : Fin N) :
    Measurable (coordinatePath R x i) :=
  (NaturalGraphicalFDD.pathMap_measurable R (x i)).comp (measurable_pi_apply i)

/-- The full coordinate paths are independent random variables, not merely
independent endpoints at a single time. -/
theorem independent_coordinatePaths (R : Rates) {N : ℕ} (x : Fin N → ℕ) :
    iIndepFun (coordinatePath R x) (law R N) :=
  iIndepFun_pi (fun i => (NaturalGraphicalFDD.pathMap_measurable R (x i)).aemeasurable)

@[simp] theorem process_zero (R : Rates) {N : ℕ} (x : Fin N → ℕ) (ω : Sample N) (i : Fin N) :
    process R x 0 ω i = (x i : ℤ) := InfiniteFlow.flow_same_time R 0 (x i) (ω i)

/-- Initial values, half-line support and actual real-time càdlàg paths hold
simultaneously for the independent coordinate family. -/
theorem ae_path_properties (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hN : NaturalHalfLine R) {N : ℕ} (x : Fin N → ℕ) :
    ∀ᵐ ω ∂law R N, ∀ i : Fin N, process R x 0 ω i=(x i : ℤ) ∧
      (∀ t : ℝ, 0 ≤ process R x t ω i) ∧ IsCadlag (fun t : ℝ => process R x t ω i) := by
  rw [ae_all_iff]
  intro i
  have h := (measurePreserving_eval (fun _ : Fin N => Graphical.law R) i).quasiMeasurePreserving.ae
    (NaturalGraphicalFDD.ae_path_properties R hR hL hN)
  filter_upwards [h] with ω hω
  exact hω (x i)

/-- Actual joint evaluation map for the independent coordinate processes. -/
def pathMap (R : Rates) {N : ℕ} (x : Fin N → ℕ) (ω : Sample N) (t : ℝ≥0) : Fin N → ℤ :=
  process R x t ω

theorem pathMap_measurable (R : Rates) {N : ℕ} (x : Fin N → ℕ) : Measurable (pathMap R x) :=
  Measurable.of_eval fun t => process_measurable R x t

/-- Actual independent N-particle evaluation-path probability law. -/
def pathLaw (R : Rates) {N : ℕ} (x : Fin N → ℕ) : Measure (ℝ≥0 → Fin N → ℤ) :=
  (law R N).map (pathMap R x)

instance pathLaw_probability (R : Rates) {N : ℕ} (x : Fin N → ℕ) : IsProbabilityMeasure (pathLaw R x) := by
  unfold pathLaw
  infer_instance

/-- The actual independent joint finite-dimensional law is the product of
the literal one-particle source minimal-kernel history weights. -/
theorem history_probability (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hN : NaturalHalfLine R) {N k : ℕ} (x : Fin N → ℕ)
    (times : Fin (k+1) → ℝ≥0) (ht : Monotone times) (a : Fin N → Fin (k+1) → ℕ) :
    law R N {ω | ∀ i : Fin N, ∀ j : Fin (k+1), process R x (times j) ω i=(a i j : ℤ)} =
      ∏ i : Fin N, ENNReal.ofReal (NaturalGraphicalFDD.fddWeight R times (a i) (x i)) := by
  have he : {ω : Sample N | ∀ i : Fin N, ∀ j : Fin (k+1), process R x (times j) ω i=(a i j : ℤ)} =
      Set.pi univ (fun i : Fin N => {η : Graphical.Sample | NaturalGraphicalFDD.History R times (a i) (x i) η}) := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_pi,Set.mem_univ,true_implies,NaturalGraphicalFDD.History,process]
  rw [he,law,Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _hi
  exact NaturalGraphicalFDD.history_probability R hR hL hN times ht (a i) (x i)

/-- The same genuine joint FDD on the constructed evaluation-path law. -/
theorem pathLaw_fdd (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hN : NaturalHalfLine R) {N k : ℕ} (x : Fin N → ℕ)
    (times : Fin (k+1) → ℝ≥0) (ht : Monotone times) (a : Fin N → Fin (k+1) → ℕ) :
    pathLaw R x {f | ∀ i : Fin N, ∀ j : Fin (k+1), f (times j) i=(a i j : ℤ)} =
      ∏ i : Fin N, ENNReal.ofReal (NaturalGraphicalFDD.fddWeight R times (a i) (x i)) := by
  have hm : MeasurableSet {f : ℝ≥0 → Fin N → ℤ | ∀ i : Fin N, ∀ j : Fin (k+1), f (times j) i=(a i j : ℤ)} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    exact measurableSet_eq_fun ((measurable_pi_apply i).comp (measurable_pi_apply (times j))) measurable_const
  rw [pathLaw,Measure.map_apply (pathMap_measurable R x) hm]
  exact history_probability R hR hL hN x times ht a

/-- Measurable noncollision survival through t: rational nonnegative
observations and the endpoint are tested explicitly. -/
def survival (R : Rates) {N : ℕ} (x : Fin N → ℕ) (t : ℝ) : Set (Sample N) :=
  {ω | StrictMono (process R x t ω) ∧
    ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ t → StrictMono (process R x q ω)}

private theorem measurableSet_strictMono (R : Rates) {N : ℕ} (x : Fin N → ℕ) (t : ℝ) :
    MeasurableSet {ω : Sample N | StrictMono (process R x t ω)} :=
  (process_measurable R x t) ((Set.to_countable {v : Fin N → ℤ | StrictMono v}).measurableSet)

theorem measurableSet_survival (R : Rates) {N : ℕ} (x : Fin N → ℕ) (t : ℝ) :
    MeasurableSet (survival R x t) := by
  apply (measurableSet_strictMono R x t).inter
  have hq (q : ℚ) : MeasurableSet {ω : Sample N | 0 ≤ (q : ℝ) → (q : ℝ) ≤ t →
      StrictMono (process R x q ω)} := by
    by_cases h0 : 0 ≤ (q : ℝ)
    · by_cases ht : (q : ℝ) ≤ t
      · simpa only [h0,ht,true_implies] using measurableSet_strictMono R x q
      · simp only [ht,IsEmpty.forall_iff,implies_true,Set.ofPred_true]
        exact MeasurableSet.univ
    · simp only [h0,IsEmpty.forall_iff,Set.ofPred_true]
      exact MeasurableSet.univ
  convert MeasurableSet.iInter hq using 1
  ext ω
  simp only [Set.mem_iInter,Set.mem_ofPred_eq]
  rfl

/-- Right continuity in a discrete state space makes rational survival plus
the endpoint exactly equivalent to survival at all real times in [0,t]. -/
theorem survival_iff_of_cadlag (R : Rates) {N : ℕ} (x : Fin N → ℕ) (t : ℝ) (ht : 0 ≤ t) (ω : Sample N)
    (hc : ∀ i, IsCadlag (fun s : ℝ => process R x s ω i)) :
    ω ∈ survival R x t ↔ ∀ s : ℝ, 0 ≤ s → s ≤ t → StrictMono (process R x s ω) := by
  constructor
  · rintro ⟨hend,hrat⟩ s hs hst
    by_cases he : s=t
    · simpa only [he] using hend
    · have hst' : s < t := lt_of_le_of_ne hst he
      have heq : ∀ᶠ u : ℝ in 𝓝[>] s, ∀ i : Fin N, process R x u ω i=process R x s ω i := by
        apply eventually_all.mpr
        intro i
        have hh := (hc i).isRightContinuous s
        rw [ContinuousWithinAt,nhds_discrete,tendsto_pure] at hh
        exact hh
      obtain ⟨v,hsv,hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp heq
      obtain ⟨q,hsq,hq⟩ := exists_rat_btwn (lt_min hsv hst')
      have hsafe := hrat q (hs.trans hsq.le) (hq.trans_le (min_le_right _ _)).le
      have heq' : process R x (q : ℝ) ω=process R x s ω :=
        funext (hv ⟨hsq,hq.trans_le (min_le_left _ _)⟩)
      rw [heq'] at hsafe
      exact hsafe
  · intro h
    exact ⟨h t ht le_rfl,fun q hq hqt => h q hq hqt⟩

/-- Actual all-real-times noncollision survival holds a.e. exactly on the
measurable rational-plus-endpoint event, for nonnegative horizons. -/
theorem ae_survival_iff (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hN : NaturalHalfLine R) {N : ℕ} (x : Fin N → ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂law R N, (ω ∈ survival R x t ↔
      ∀ s : ℝ, 0 ≤ s → s ≤ t → StrictMono (process R x s ω)) := by
  filter_upwards [ae_path_properties R hR hL hN x] with ω hω
  exact survival_iff_of_cadlag R x t ht ω (fun i => (hω i).2.2)

/-- Actual noncollision-killed subprobability path law through the fixed
horizon t. Its construction makes no Karlin--McGregor or hitting-time claim. -/
def killedPathLaw (R : Rates) {N : ℕ} (x : Fin N → ℕ) (t : ℝ) : Measure (ℝ≥0 → Fin N → ℤ) :=
  ((law R N).restrict (survival R x t)).map (pathMap R x)

theorem killedPathLaw_mass (R : Rates) {N : ℕ} (x : Fin N → ℕ) (t : ℝ) :
    killedPathLaw R x t univ = law R N (survival R x t) := by
  rw [killedPathLaw,Measure.map_apply (pathMap_measurable R x) MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]

theorem killedPathLaw_mass_le_one (R : Rates) {N : ℕ} (x : Fin N → ℕ) (t : ℝ) :
    killedPathLaw R x t univ ≤ 1 := by
  rw [killedPathLaw_mass]
  exact (measure_mono (subset_univ _)).trans_eq measure_univ

/-- The whole real-time extensions of the coordinate paths are independent
as well; this includes their constant negative-time extensions. -/
theorem independent_realPaths (R : Rates) {N : ℕ} (x : Fin N → ℕ) :
    iIndepFun (fun i : Fin N => fun ω : Sample N => fun t : ℝ => process R x t ω i) (law R N) := by
  exact iIndepFun_pi (fun i => (Measurable.of_eval fun t : ℝ =>
    InfiniteFlow.flow_measurable R 0 t (x i)).aemeasurable)

instance killedPathLaw_finite (R : Rates) {N : ℕ} (x : Fin N → ℕ) (t : ℝ) :
    IsFiniteMeasure (killedPathLaw R x t) :=
  ⟨(killedPathLaw_mass_le_one R x t).trans_lt ENNReal.one_lt_top⟩

/-- The killed path law is the actual independent path probability
restricted to noncollision survival, before pushing to evaluation paths. -/
theorem killedPathLaw_apply (R : Rates) {N : ℕ} (x : Fin N → ℕ) (t : ℝ)
    (A : Set (ℝ≥0 → Fin N → ℤ)) (hA : MeasurableSet A) :
    killedPathLaw R x t A = law R N ((pathMap R x) ⁻¹' A ∩ survival R x t) := by
  rw [killedPathLaw,Measure.map_apply (pathMap_measurable R x) hA,
    Measure.restrict_apply ((pathMap_measurable R x) hA)]

end KM.Graphical.NaturalIndependentPaths
