module

public import KM.Graphical.AdmissibleKilledKM

/-! For a chamber start, the actual coalescing flow is killed at the first
failure of closed-horizon strict order or liveness. All row coordinates
use the same complete clock field. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace KM.Graphical.SharedStoppedPath
open AdmissibleKilledProcess
open UnboundedKilledPaths (chamberIntegers)
open InfiniteFlow NaturalNonnegativeFlow

/-- Actual shared row at time zero start. -/
def rawRow (R : Rates) (dual : Bool) {n : ℕ} (x : Chamber R.lattice n)
    (ω : Sample) (t : ℝ) : AdmissibleKilledProcess.Row n :=
  fun i => flow (activeRates R dual) 0 t (chamberIntegers x i) ω

/-- The jointly càdlàg row assembled from coordinate maps of a single
typed coalescing flow. Its law samples just one field. -/
def rowMap (R : Rates) (dual : Bool) {n : ℕ} (x : Chamber R.lattice n)
    (ω : Sample) : PathSpace.Space (AdmissibleKilledProcess.Row n) :=
  AdmissibleIndependentPaths.cadlagPathMap R dual (chamberIntegers x) (fun _ => ω)

theorem rowMap_measurable (R : Rates) (dual : Bool) {n : ℕ} (x : Chamber R.lattice n) :
    Measurable (rowMap R dual x) :=
  (AdmissibleIndependentPaths.cadlagPathMap_measurable R dual _).comp
    (Measurable.of_eval fun _ => measurable_id)

theorem ae_rowMap_eq_raw (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    (x : Chamber R.lattice n) :
    ∀ᵐ ω ∂law (activeRates R dual), ∀ t : ℝ,
      PathSpace.eval t (rowMap R dual x ω) = rawRow R dual x ω t := by
  have h : ∀ᵐ ω ∂law (activeRates R dual), ∀ i : Fin n,
      (AdmissibleIndependentPaths.cadlagCoordinate R dual (chamberIntegers x i) ω).val =
        AdmissibleIndependentPaths.realCoordinate R dual (chamberIntegers x i) ω :=
    ae_all_iff.mpr fun i =>
      AdmissibleIndependentPaths.ae_cadlagCoordinate_eq R hA dual (chamberIntegers x i)
  filter_upwards [h] with ω hω t
  exact funext fun i => congrFun (hω i) t

/-- Apply the same closed-horizon killing map used for the independent row. -/
def killedMap (R : Rates) (dual : Bool) {n : ℕ} (x : Chamber R.lattice n)
    (ω : Sample) : PathSpace.Space (AdmissibleKilledProcess.State R n) :=
  PathSpace.pathMap (process R) (process_cadlag R) (rowMap R dual x ω)

theorem killedMap_measurable (R : Rates) (dual : Bool) {n : ℕ} (x : Chamber R.lattice n) :
    Measurable (killedMap R dual x) :=
  (PathSpace.measurable_pathMap _ _ (process_measurable R)).comp (rowMap_measurable R dual x)

/-- The actual stopped coalescing row law, as an explicit probability
measure on cemetery-valued càdlàg paths. -/
def cadlagLaw (R : Rates) (dual : Bool) {n : ℕ} (x : Chamber R.lattice n) :
    Measure (PathSpace.Space (AdmissibleKilledProcess.State R n)) :=
  (law (activeRates R dual)).map (killedMap R dual x)

instance cadlagLaw_probability (R : Rates) (dual : Bool) {n : ℕ} (x : Chamber R.lattice n) :
    IsProbabilityMeasure (cadlagLaw R dual x) :=
  (Measure.isProbabilityMeasure_map_iff (killedMap_measurable R dual x).aemeasurable).mpr
    inferInstance

/-- A strict live shared endpoint rules out both earlier coalescence and
earlier absorption at the half-line cemetery. -/
theorem valid_of_valid_endpoint (R : Rates) (dual : Bool) {n : ℕ}
    (x : Chamber R.lattice n) {ω : Sample}
    (hg : NonnegativeGood (activeRates R dual) ω)
    {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t)
    (hend : validConfig R (rawRow R dual x ω t)) : validConfig R (rawRow R dual x ω u) := by
  let A := activeRates R dual
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hstart : chamberIntegers x i ≤ chamberIntegers x j :=
      (AdmissibleKilledLocalization.chamber_valid x).1.monotone hij.le
    have hle : rawRow R dual x ω u i ≤ rawRow R dual x ω u j :=
      flow_monotone hg 0 le_rfl u hstart
    apply lt_of_le_of_ne hle
    intro he
    have hfinal : rawRow R dual x ω t i = rawRow R dual x ω t j :=
      flow_permanent_coalescence hg le_rfl hu hut he
    exact (hend.1 hij).ne hfinal
  · intro i
    by_cases hL : R.lattice = .bilateral
    · exact Or.inl hL
    · have hhalf : R.lattice = .halfLine := by cases h : R.lattice <;> simp_all
      have hAhalf : A.lattice = .halfLine :=
        (SharedKilledGenerator.active_lattice R dual).trans hhalf
      apply Or.inr
      by_contra! hneg
      have hcomp : rawRow R dual x ω t i =
          flow A u t (rawRow R dual x ω u i) ω :=
        flow_comp hg le_rfl hu hut _
      have hfixed := flow_negative_fixed A hAhalf ω u t (rawRow R dual x ω u i) hneg
      have hn := (hend.2 i).resolve_left hL
      rw [hcomp, hfixed] at hn
      exact hneg.not_ge hn

/-- Killing the shared row agrees almost surely with packing its terminal
label, simultaneously at all nonnegative times. This uses no-return of
the shared flow, not a change to the closed-horizon killing map. -/
theorem ae_killedMap_eval (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x : Chamber R.lattice n) :
    ∀ᵐ ω ∂law (activeRates R dual), ∀ t : ℝ, 0 ≤ t →
      PathSpace.eval t (killedMap R dual x ω) = pack R (rawRow R dual x ω t) := by
  classical
  filter_upwards [ae_rowMap_eq_raw R hA dual x,
    AdmissibleCoalescingLaw.ae_active_nonnegativeGood R hA dual] with ω he hg t ht
  change process R t (rowMap R dual x ω) = _
  have hs : rowMap R dual x ω ∈ survival R t ↔ validConfig R (rawRow R dual x ω t) := by
    constructor
    · intro h
      simpa only [he] using h t ht (le_max_left _ _)
    · intro h u hu hut
      rw [max_eq_left ht] at hut
      rw [he u]
      exact valid_of_valid_endpoint R dual x hg hu hut h
  by_cases hv : validConfig R (rawRow R dual x ω t)
  · rw [process, ite_eq_left (hs.mpr hv), max_eq_left ht, he]
  · simp only [process, ite_eq_right (fun h => hv (hs.mp h)), pack, dite_eq_right hv]

theorem live_endpoint (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    (x y : Chamber R.lattice n) (t : ℝ) (ht : 0 ≤ t) :
    cadlagLaw R dual x {f | PathSpace.eval t f = some (chamberLive y)} =
      ENNReal.ofReal (kmDet R dual t x y) := by
  rw [cadlagLaw, Measure.map_apply (killedMap_measurable R dual x)
    (measurableSet_eq_fun (PathSpace.measurable_eval t) measurable_const)]
  refine (measure_congr ?_).trans (SharedKMCoupling.endpoint_eq_kmDet R hA dual x y t ht)
  filter_upwards [ae_killedMap_eval R hA dual x] with ω hω
  change (PathSpace.eval t (killedMap R dual x ω) = some (chamberLive y)) =
    (rawRow R dual x ω t = chamberIntegers y)
  rw [hω t ht, pack_eq_some_iff]
  rfl

private theorem probability_cemetery {R : Rates} {n : ℕ}
    (μ : Measure (PathSpace.Space (AdmissibleKilledProcess.State R n))) [IsProbabilityMeasure μ] (t : ℝ) :
    μ {f | PathSpace.eval t f = none} =
      1 - ∑' y : Live R n, μ {f | PathSpace.eval t f = some y} := by
  let F (y : Live R n) := {f : PathSpace.Space (AdmissibleKilledProcess.State R n) | PathSpace.eval t f = some y}
  have hm (y : Live R n) : MeasurableSet (F y) :=
    measurableSet_eq_fun (PathSpace.measurable_eval _) measurable_const
  have hd : Pairwise (fun a b : Live R n => Disjoint (F a) (F b)) := by
    intro a b hab
    exact Set.disjoint_left.mpr fun _ ha hb => hab (Option.some.inj (ha.symm.trans hb))
  have hu : {f : PathSpace.Space (AdmissibleKilledProcess.State R n) | PathSpace.eval t f = none} =
      (⋃ y, F y)ᶜ := by
    ext f
    cases h : PathSpace.eval t f <;> simp [F, h]
  rw [hu, measure_compl (MeasurableSet.iUnion hm) (measure_ne_top _ _), measure_univ,
    measure_iUnion hd hm]

/-- The two actual endpoint laws coincide also at the cemetery. -/
theorem endpoint_eq_independent (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    (x : Chamber R.lattice n) (t : ℝ) (ht : 0 ≤ t) (w : AdmissibleKilledProcess.State R n) :
    cadlagLaw R dual x {f | PathSpace.eval t f = w} =
      AdmissibleKilledProcess.cadlagLaw R dual x {f | PathSpace.eval t f = w} := by
  have hl (y : Live R n) :
      cadlagLaw R dual x {f | PathSpace.eval t f = some y} =
        AdmissibleKilledProcess.cadlagLaw R dual x {f | PathSpace.eval t f = some y} := by
    rw [← chamberLive_liveChamber y, live_endpoint R hA dual x _ t ht,
      AdmissibleKilledKM.cadlagLaw_liveEndpoint_eq_kmDet R hA dual x _ t ht]
  cases w with
  | some y => exact hl y
  | none =>
    rw [probability_cemetery, probability_cemetery]
    congr 1
    exact tsum_congr hl

theorem ae_absorbing (R : Rates) (dual : Bool) {n : ℕ} (x : Chamber R.lattice n)
    (s t : ℝ) (hst : s ≤ t) :
    ∀ᵐ f ∂cadlagLaw R dual x, PathSpace.eval s f = none → PathSpace.eval t f = none := by
  rw [cadlagLaw, ae_map_iff (killedMap_measurable R dual x).aemeasurable (by
    simp only [imp_iff_not_or, Set.ofPred_or]
    exact (measurableSet_eq_fun (PathSpace.measurable_eval s) measurable_const).compl.union
      (measurableSet_eq_fun (PathSpace.measurable_eval t) measurable_const))]
  exact ae_of_all _ fun ω => process_absorbing (rowMap R dual x ω) hst

#print axioms valid_of_valid_endpoint
#print axioms ae_killedMap_eval
#print axioms endpoint_eq_independent

end KM.Graphical.SharedStoppedPath
