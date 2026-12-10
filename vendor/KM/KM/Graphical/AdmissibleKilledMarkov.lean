module

public import KM.Graphical.AdmissibleKilledProcess
public import KM.Graphical.NaturalKilledMarkov

/-! Deterministic-time Markov factorization of the actual cemetery-valued
independent paths, for either source lattice and parity. The transition
probabilities are endpoint probabilities of the constructed process. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace KM.Graphical.AdmissibleKilledMarkov
open AdmissibleKilledProcess
open NaturalKilledMarkov (PastSpace FutureSpace pastFields futureFields zeroFields
  futurePaths pastPaths pastPaths_measurable futurePaths_measurable)
open UnboundedKilledPaths (observation observation_iff chamberIntegers)
open AdmissibleKilledLocalization (observation_congr_horizon)
open InfiniteFlow FlowShift FullPastFlowFactorization

/-- Safety at rational times and the exact terminal time. -/
def observedSurvival (R : Rates) {n : ℕ} (t : ℝ≥0) : Set (Fin n → ℝ≥0 → ℤ) :=
  {f | validConfig R (fun i => f i t) ∧
    ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ t → validConfig R (fun i => f i (q : ℝ).toNNReal)}

theorem measurableSet_observedSurvival (R : Rates) {n : ℕ} (t : ℝ≥0) :
    MeasurableSet (observedSurvival R (n := n) t) := by
  have he (u : ℝ≥0) : Measurable (fun f : Fin n → ℝ≥0 → ℤ => fun i => f i u) :=
    Measurable.of_eval fun i => (measurable_pi_apply u).comp (measurable_pi_apply i)
  have hs : Measurable (fun v : Fin n → ℤ => validConfig R v) :=
    (Set.to_countable _).measurableSet.mem
  exact ((hs.comp (he t)).and (Measurable.forall fun q : ℚ => measurable_const.imp
    (measurable_const.imp (hs.comp (he (q : ℝ).toNNReal))))).setOf

def observedProcess (R : Rates) {n : ℕ} (t : ℝ≥0) (f : Fin n → ℝ≥0 → ℤ) :
    AdmissibleKilledProcess.State R n :=
  if f ∈ observedSurvival R t then pack R (fun i => f i t) else none

theorem observedProcess_measurable (R : Rates) {n : ℕ} (t : ℝ≥0) :
    Measurable (observedProcess R (n := n) t) := by
  have he : Measurable (fun f : Fin n → ℝ≥0 → ℤ => fun i => f i t) :=
    Measurable.of_eval fun i => (measurable_pi_apply t).comp (measurable_pi_apply i)
  exact ((measurable_of_countable (pack R)).comp he).ite
    (measurableSet_observedSurvival R t) measurable_const

theorem observedProcess_eq_some_iff (R : Rates) {n : ℕ} (t : ℝ≥0)
    (f : Fin n → ℝ≥0 → ℤ) (y : Live R n) :
    observedProcess R t f = some y ↔ f ∈ observation (validConfig R) t y.val := by
  have he : f ∈ observation (validConfig R) t y.val ↔
      (fun i => f i t) = y.val ∧ f ∈ observedSurvival R t := by
    simp only [observation, observedSurvival, mem_ofPred_eq, Real.toNNReal_coe]
  rw [he]
  by_cases hs : f ∈ observedSurvival R t <;> simp [observedProcess, hs, pack_eq_some_iff]

private theorem state_ext {α : Type*} (z w : Option α)
    (h : ∀ y : α, z = some y ↔ w = some y) : z = w := by
  cases z with
  | none =>
    cases w with
    | none => rfl
    | some w => exact (Option.some_ne_none _ ((h w).mpr rfl).symm).elim
  | some z => exact ((h z).mp rfl).symm

theorem observedProcess_congr (R : Rates) {n : ℕ} (t : ℝ≥0) (f g : Fin n → ℝ≥0 → ℤ)
    (h : ∀ u : ℝ≥0, u ≤ t → ∀ i, f i u = g i u) :
    observedProcess R t f = observedProcess R t g := by
  apply state_ext
  intro y
  simp only [observedProcess_eq_some_iff]
  exact observation_congr_horizon _ t t.2 y.val (fun u hu i => h u (by exact_mod_cast hu) i)

theorem observedProcess_eq_some_iff_closed (R : Rates) {n : ℕ} (t : ℝ≥0)
    (f : ℝ → AdmissibleKilledProcess.Row n) (hf : IsRightContinuous f) (y : Live R n) :
    observedProcess R t (fun i u => f u i) = some y ↔
      f t = y.val ∧ ∀ u : ℝ, 0 ≤ u → u ≤ t → validConfig R (f u) := by
  rw [observedProcess_eq_some_iff]
  exact observation_iff _ f hf t t.2 y.val

theorem observedProcess_eq_process (R : Rates) {n : ℕ} (t : ℝ≥0)
    (f : PathSpace.Space (AdmissibleKilledProcess.Row n)) :
    observedProcess R t (fun i u => PathSpace.eval u f i) = process R t f := by
  apply state_ext
  intro y
  rw [process_eq_some_iff]
  change observedProcess R t (fun i u => f.val u i) = some y ↔ _
  rw [observedProcess_eq_some_iff_closed R t f.val f.property.isRightContinuous y]
  have ht : max (t : ℝ) 0 = (t : ℝ) := max_eq_left t.2
  simp only [AdmissibleKilledProcess.survival, mem_ofPred_eq, ht, PathSpace.eval]

/-- Actual independent integer paths before the càdlàg modification. -/
def rawPaths (R : Rates) (dual : Bool) {n : ℕ} (x : Chamber R.lattice n)
    (ω : AdmissibleIndependentPaths.Sample n) : Fin n → ℝ≥0 → ℤ :=
  fun i u => AdmissibleIndependentPaths.process R dual (chamberIntegers x) u ω i

def killedMap (R : Rates) (dual : Bool) {n : ℕ} (x : Chamber R.lattice n)
    (ω : AdmissibleIndependentPaths.Sample n) : PathSpace.Space (AdmissibleKilledProcess.State R n) :=
  PathSpace.pathMap (process R) (process_cadlag R)
    (AdmissibleIndependentPaths.cadlagPathMap R dual (chamberIntegers x) ω)

theorem killedMap_measurable (R : Rates) (dual : Bool) {n : ℕ} (x : Chamber R.lattice n) :
    Measurable (killedMap R dual x) :=
  (PathSpace.measurable_pathMap _ _ (process_measurable R)).comp
    (AdmissibleIndependentPaths.cadlagPathMap_measurable R dual _)

theorem cadlagLaw_eq_map (R : Rates) (dual : Bool) {n : ℕ} (x : Chamber R.lattice n) :
    cadlagLaw R dual x = (AdmissibleIndependentPaths.clockLaw R dual n).map (killedMap R dual x) := by
  exact Measure.map_map (PathSpace.measurable_pathMap _ _ (process_measurable R))
    (AdmissibleIndependentPaths.cadlagPathMap_measurable R dual _)

theorem ae_killedMap_eq_observed (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x : Chamber R.lattice n) :
    ∀ᵐ ω ∂AdmissibleIndependentPaths.clockLaw R dual n, ∀ t : ℝ≥0,
      PathSpace.eval t (killedMap R dual x ω) = observedProcess R t (rawPaths R dual x ω) := by
  filter_upwards [AdmissibleIndependentPaths.ae_joint_agreement R hA dual (chamberIntegers x)]
    with ω hω t
  change process R t (AdmissibleIndependentPaths.cadlagPathMap R dual _ ω) = _
  rw [← observedProcess_eq_process R t]
  exact observedProcess_congr R t _ _ (fun u _ i => congrFun (hω u) i)

/-- A joint past-field version of the observed history, clamped only
outside its deterministic observation interval. -/
abbrev PastTime (s : ℝ≥0) := {u : ℝ≥0 // u ≤ s}
abbrev KilledPastSpace (R : Rates) (n : ℕ) (s : ℝ≥0) := PastTime s → AdmissibleKilledProcess.State R n

def past (R : Rates) {n : ℕ} (s : ℝ≥0) (f : PathSpace.Space (AdmissibleKilledProcess.State R n)) :
    KilledPastSpace R n s := fun u => PathSpace.eval u.val f

theorem past_measurable (R : Rates) {n : ℕ} (s : ℝ≥0) : Measurable (past R (n := n) s) :=
  Measurable.of_eval fun u => PathSpace.measurable_eval u.val

def observedPast (R : Rates) {n : ℕ} (s : ℝ≥0) (x : Chamber R.lattice n)
    (P : PastSpace n s) : KilledPastSpace R n s :=
  fun u => observedProcess R u.val (pastPaths s (chamberIntegers x) P)

theorem observedPast_measurable (R : Rates) {n : ℕ} (s : ℝ≥0) (x : Chamber R.lattice n) :
    Measurable (observedPast R s x) :=
  Measurable.of_eval fun u => (observedProcess_measurable R u.val).comp (pastPaths_measurable s _)

theorem ae_killedPast_eq_observed (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (s : ℝ≥0) (x : Chamber R.lattice n) :
    ∀ᵐ ω ∂AdmissibleIndependentPaths.clockLaw R dual n,
      past R s (killedMap R dual x ω) = observedPast R s x (pastFields (activeRates R dual) n s ω) := by
  filter_upwards [ae_killedMap_eq_observed R hA dual x] with ω hω
  funext u
  change PathSpace.eval u.val (killedMap R dual x ω) = _
  rw [hω u.val]
  apply observedProcess_congr
  intro v hv i
  have hvs : (v : ℝ) ≤ s := by exact_mod_cast hv.trans u.property
  change flow (activeRates R dual) 0 v (chamberIntegers x i) (ω i) =
    flow (activeRates R dual) 0 (min (v : ℝ) s) (chamberIntegers x i) (ω i)
  rw [min_eq_left hvs]

/-- Actual shifted continuation law from a fixed live start, for any
target including the absorbing cemetery. -/
theorem observedFuture_mass (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (s t : ℝ≥0) (z : Chamber R.lattice n) (w : AdmissibleKilledProcess.State R n) :
    AdmissibleIndependentPaths.clockLaw R dual n
      {ω | observedProcess R t
        (futurePaths (chamberIntegers z) (futureFields (activeRates R dual) n s ω)) = w} =
      cadlagLaw R dual z {f | PathSpace.eval t f = w} := by
  let U : Set (FutureSpace n) :=
    {F | observedProcess R t (futurePaths (chamberIntegers z) F) = w}
  have hU : MeasurableSet U :=
    measurableSet_eq_fun ((observedProcess_measurable R t).comp (futurePaths_measurable _))
      measurable_const
  have he := congrArg (fun μ : Measure (FutureSpace n) => μ U)
    (NaturalKilledMarkov.futureFields_law_eq (activeRates R dual) n s)
  rw [Measure.map_apply (NaturalKilledMarkov.futureFields_measurable _ _ _) hU,
    Measure.map_apply (NaturalKilledMarkov.zeroFields_measurable _ _) hU] at he
  change AdmissibleIndependentPaths.clockLaw R dual n (_ ⁻¹' U) =
    AdmissibleIndependentPaths.clockLaw R dual n (_ ⁻¹' U) at he
  rw [cadlagLaw_eq_map, Measure.map_apply (killedMap_measurable R dual z)
    (measurableSet_eq_fun (PathSpace.measurable_eval t) measurable_const)]
  refine he.trans (measure_congr ?_)
  filter_upwards [ae_killedMap_eq_observed R hA dual z] with ω hω
  apply propext
  change observedProcess R t (futurePaths (chamberIntegers z)
    (zeroFields (activeRates R dual) n ω)) = w ↔ PathSpace.eval t (killedMap R dual z ω) = w
  have hh : futurePaths (chamberIntegers z) (zeroFields (activeRates R dual) n ω) =
      rawPaths R dual z ω := by
    funext i u
    change flow (activeRates R dual) ((0 : ℝ≥0) : ℝ) u (chamberIntegers z i) (ω i) =
      flow (activeRates R dual) 0 u (chamberIntegers z i) (ω i)
    rw [NNReal.coe_zero]
  rw [hω t, hh]

/-- On actual clock realizations, continuation from a live state at the
cut agrees with the shifted killed observation on the closed future horizon. -/
theorem ae_killedMap_cut (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (s t : ℝ≥0) (x z : Chamber R.lattice n) :
    ∀ᵐ ω ∂AdmissibleIndependentPaths.clockLaw R dual n,
      PathSpace.eval s (killedMap R dual x ω) = some (chamberLive z) →
        PathSpace.eval ((s : ℝ) + t) (killedMap R dual x ω) =
          observedProcess R t
            (futurePaths (chamberIntegers z) (futureFields (activeRates R dual) n s ω)) := by
  let A := activeRates R dual
  let X (ω : AdmissibleIndependentPaths.Sample n) (u : ℝ) :=
    AdmissibleIndependentPaths.process R dual (chamberIntegers x) u ω
  let Z (ω : AdmissibleIndependentPaths.Sample n) (u : ℝ) : AdmissibleKilledProcess.Row n :=
    fun i => flow A s ((s : ℝ)+u) (chamberIntegers z i) (ω i)
  filter_upwards [AdmissibleKilledLocalization.ae_independent_good R hA dual n,
    AdmissibleIndependentPaths.ae_process_cadlag R hA dual (chamberIntegers x),
    ae_killedMap_eq_observed R hA dual x] with ω hg hc ho hz
  have hzs : X ω s = chamberIntegers z ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ s → validConfig R (X ω u) := by
    rw [ho s] at hz
    exact (observedProcess_eq_some_iff_closed R s (X ω) hc.isRightContinuous
      (chamberLive z)).mp hz
  have he (u : ℝ) (hu : 0 ≤ u) : X ω ((s : ℝ)+u) = Z ω u := by
    funext i
    change flow A 0 ((s : ℝ)+u) _ (ω i) = flow A s ((s : ℝ)+u) _ (ω i)
    rw [NaturalNonnegativeFlow.flow_comp (hg i) (s := 0) (u := (s : ℝ))
      (t := (s : ℝ)+u) le_rfl s.2 (le_add_of_nonneg_right hu)]
    congr 1
    exact congrFun hzs.1 i
  have hzrc : IsRightContinuous (Z ω) := by
    intro u
    apply continuousWithinAt_pi.mpr
    intro i
    change ContinuousWithinAt (fun r : ℝ => flow A s ((s : ℝ)+r) (chamberIntegers z i) (ω i))
      (Ioi u) u
    exact (NaturalNonnegativeFlow.flow_isCadlag (hg i) s s.2 (chamberIntegers z i)).isRightContinuous _ |>.comp
      (continuousWithinAt_const.add continuousWithinAt_id) (fun v hv => by
        simp only [mem_Ioi] at hv ⊢
        linarith)
  rw [← NNReal.coe_add, ho (s+t)]
  have hfuture : futurePaths (chamberIntegers z) (futureFields A n s ω) =
      fun i (u : ℝ≥0) => Z ω u i := by
    funext i u
    simp only [A, Z, futurePaths, futureFields, shiftedPositiveFlowMap, NNReal.coe_zero, add_zero]
  change observedProcess R (s+t) (fun i u => X ω u i) =
    observedProcess R t (futurePaths (chamberIntegers z) (futureFields A n s ω))
  rw [hfuture]
  apply state_ext
  intro y
  rw [observedProcess_eq_some_iff_closed R (s+t) (X ω) hc.isRightContinuous,
    observedProcess_eq_some_iff_closed R t _ hzrc]
  rw [NNReal.coe_add, he t t.2]
  apply and_congr_right
  intro _
  constructor
  · intro hall u hu hut
    rw [← he u hu]
    exact hall ((s : ℝ)+u) (add_nonneg s.2 hu) (by linarith)
  · intro hfuture u hu hut
    by_cases hus : u ≤ s
    · exact hzs.2 u hu hus
    · have hsu : 0 ≤ u-(s : ℝ) := by linarith
      have hh := hfuture (u-(s : ℝ)) hsu (by linarith)
      rw [← he (u-(s : ℝ)) hsu] at hh
      simpa only [add_sub_cancel] using hh

/-- Deterministic-time Markov factorization against any measurable event of
the complete actual killed history and any target, for a live current state. -/
theorem killed_past_live_bridge (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (s t : ℝ≥0) (x z : Chamber R.lattice n) (w : AdmissibleKilledProcess.State R n)
    (C : Set (KilledPastSpace R n s)) (hC : MeasurableSet C) :
    cadlagLaw R dual x {f | past R s f ∈ C ∧ PathSpace.eval s f = some (chamberLive z) ∧
      PathSpace.eval ((s : ℝ)+t) f = w} =
    cadlagLaw R dual x {f | past R s f ∈ C ∧ PathSpace.eval s f = some (chamberLive z)} *
      cadlagLaw R dual z {f | PathSpace.eval t f = w} := by
  let A := activeRates R dual
  let P : Set (PastSpace n s) := {p | observedPast R s x p ∈ C ∧
    observedPast R s x p ⟨s, le_rfl⟩ = some (chamberLive z)}
  let F : Set (FutureSpace n) := {f | observedProcess R t (futurePaths (chamberIntegers z) f) = w}
  have hP : MeasurableSet P := ((observedPast_measurable R s x) hC).inter
    (measurableSet_eq_fun ((measurable_pi_apply _).comp (observedPast_measurable R s x)) measurable_const)
  have hF : MeasurableSet F :=
    measurableSet_eq_fun ((observedProcess_measurable R t).comp (futurePaths_measurable _))
      measurable_const
  have hpast := ae_killedPast_eq_observed R hA dual s x
  have hcut := ae_killedMap_cut R hA dual s t x z
  have hleft : MeasurableSet {f : PathSpace.Space (AdmissibleKilledProcess.State R n) |
      past R s f ∈ C ∧ PathSpace.eval s f = some (chamberLive z) ∧
        PathSpace.eval ((s : ℝ)+t) f = w} :=
    ((past_measurable R s) hC).inter
      ((measurableSet_eq_fun (PathSpace.measurable_eval s) measurable_const).inter
        (measurableSet_eq_fun (PathSpace.measurable_eval ((s : ℝ)+t)) measurable_const))
  have hright : MeasurableSet {f : PathSpace.Space (AdmissibleKilledProcess.State R n) |
      past R s f ∈ C ∧ PathSpace.eval s f = some (chamberLive z)} :=
    ((past_measurable R s) hC).inter (measurableSet_eq_fun (PathSpace.measurable_eval s) measurable_const)
  rw [cadlagLaw_eq_map R dual x, Measure.map_apply (killedMap_measurable R dual _) hleft,
    Measure.map_apply (killedMap_measurable R dual _) hright]
  calc
    _ = AdmissibleIndependentPaths.clockLaw R dual n
        ((pastFields A n s) ⁻¹' P ∩ (futureFields A n s) ⁻¹' F) := by
      apply measure_congr
      filter_upwards [hpast, hcut] with ω hω hc
      apply propext
      change (_ ∧ (_ ∧ _)) ↔ ((observedPast R s x _ ∈ C ∧
        observedPast R s x _ ⟨s,le_rfl⟩ = _) ∧ _)
      rw [← hω]
      change (_ ∧ (PathSpace.eval s (killedMap R dual x ω) = _ ∧ _)) ↔
        ((_ ∧ PathSpace.eval s (killedMap R dual x ω) = _) ∧ _)
      rw [and_assoc]
      apply and_congr_right
      intro _
      exact and_congr_right (fun hz => by rw [hc hz]; rfl)
    _ = AdmissibleIndependentPaths.clockLaw R dual n ((pastFields A n s) ⁻¹' P) *
        AdmissibleIndependentPaths.clockLaw R dual n ((futureFields A n s) ⁻¹' F) :=
      (NaturalKilledMarkov.pastFields_indep_futureFields A n s).measure_inter_preimage_eq_mul P F hP hF
    _ = _ := by
      rw [show AdmissibleIndependentPaths.clockLaw R dual n ((futureFields A n s) ⁻¹' F) =
        cadlagLaw R dual z {f | PathSpace.eval t f = w} from observedFuture_mass R hA dual s t z w]
      congr 1
      apply measure_congr
      filter_upwards [hpast] with ω hω
      apply propext
      change (observedPast R s x _ ∈ C ∧ observedPast R s x _ ⟨s,le_rfl⟩ = _) ↔ _
      rw [← hω]
      rfl

#print axioms killed_past_live_bridge

end KM.Graphical.AdmissibleKilledMarkov
