module
public import KM.Graphical.NaturalKilledProcess
public import KM.Graphical.NaturalClockFactorization
public import KM.Graphical.NaturalNonnegativeFlow

/-! Deterministic-cut factorization for actual independent natural killed
paths. No strong Markov or first equality-hit claim is used. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology
namespace KM.Graphical.NaturalKilledMarkov
open InfiniteFlow FlowShift FullPastFlowFactorization IndependentFiniteLocality

/-- Independent pairs in separate coordinates give independent complete
first and second vector fields, without restricting their output carriers. -/
theorem pi_indep_vectors {ι Ω A B : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ι → Ω → A) (g : ι → Ω → B)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hi : ∀ i, IndepFun (f i) (g i) (μ i)) :
    IndepFun (fun (ω : ι → Ω) i => f i (ω i)) (fun (ω : ι → Ω) i => g i (ω i)) (Measure.pi μ) := by
  have hfm : Measurable (fun (ω : ι → Ω) i => f i (ω i)) :=
    Measurable.of_eval fun i => (hf i).comp (measurable_pi_apply i)
  have hgm : Measurable (fun (ω : ι → Ω) i => g i (ω i)) :=
    Measurable.of_eval fun i => (hg i).comp (measurable_pi_apply i)
  apply (indepFun_iff_map_prod_eq_prod_map_map hfm.aemeasurable hgm.aemeasurable).mpr
  let H : (ι → A × B) → (ι → A) × (ι → B) := fun p => (fun i => (p i).1, fun i => (p i).2)
  have hH : Measurable H := (MeasurableEquiv.arrowProdEquivProdArrow A B ι).measurable
  have hp : Measurable (fun ω : ι → Ω => fun i => (f i (ω i),g i (ω i))) :=
    Measurable.of_eval fun i => ((hf i).prodMk (hg i)).comp (measurable_pi_apply i)
  have he : (Measure.pi μ).map (fun ω => ((fun i => f i (ω i)),fun i => g i (ω i))) =
      ((Measure.pi μ).map (fun ω i => (f i (ω i),g i (ω i)))).map H :=
    (Measure.map_map hH hp).symm
  rw [he, Measure.pi_map_pi (fun i => ((hf i).prodMk (hg i)).aemeasurable)]
  have hpair : (fun i => (μ i).map (fun ω => (f i ω,g i ω))) =
      (fun i => ((μ i).map (f i)).prod ((μ i).map (g i))) :=
    funext fun i => (hi i).map_prod_eq_prod_map_map (hf i).aemeasurable (hg i).aemeasurable
  rw [hpair]
  have hpres := measurePreserving_arrowProdEquivProdArrow A B ι
    (fun i => (μ i).map (f i)) (fun i => (μ i).map (g i))
  rw [show (Measure.pi (fun i => ((μ i).map (f i)).prod ((μ i).map (g i)))).map H =
      (Measure.pi (fun i => (μ i).map (f i))).prod (Measure.pi (fun i => (μ i).map (g i)))
      from hpres.map_eq]
  rw [Measure.pi_map_pi (fun i => (hf i).aemeasurable),
    Measure.pi_map_pi (fun i => (hg i).aemeasurable)]

abbrev PastSpace (n : ℕ) (s : ℝ≥0) := Fin n → FullPastSpace s
abbrev FutureSpace (n : ℕ) := Fin n → ℝ≥0 → ℝ≥0 → ℤ → ℤ

def pastFields (R : Rates) (n : ℕ) (s : ℝ≥0) (ω : NaturalIndependentPaths.Sample n) : PastSpace n s :=
  fun i => fullPastFlowMap R s (ω i)

def futureFields (R : Rates) (n : ℕ) (s : ℝ≥0) (ω : NaturalIndependentPaths.Sample n) : FutureSpace n :=
  fun i => shiftedPositiveFlowMap R s (ω i)

def zeroFields (R : Rates) (n : ℕ) (ω : NaturalIndependentPaths.Sample n) : FutureSpace n :=
  fun i => positiveFlowMap R (ω i)

theorem pastFields_measurable (R : Rates) (n : ℕ) (s : ℝ≥0) : Measurable (pastFields R n s) :=
  Measurable.of_eval fun i => (fullPastFlowMap_measurable R s).comp (measurable_pi_apply i)

theorem futureFields_measurable (R : Rates) (n : ℕ) (s : ℝ≥0) : Measurable (futureFields R n s) :=
  Measurable.of_eval fun i => (shiftedPositiveFlowMap_measurable R s).comp (measurable_pi_apply i)

theorem zeroFields_measurable (R : Rates) (n : ℕ) : Measurable (zeroFields R n) :=
  Measurable.of_eval fun i => (positiveFlowMap_measurable R).comp (measurable_pi_apply i)

theorem pastFields_indep_futureFields (R : Rates) (n : ℕ) (s : ℝ≥0) :
    IndepFun (pastFields R n s) (futureFields R n s) (NaturalIndependentPaths.law R n) :=
  pi_indep_vectors (fun _ => law R) (fun _ => fullPastFlowMap R s)
    (fun _ => shiftedPositiveFlowMap R s)
    (fun _ => fullPastFlowMap_measurable R s) (fun _ => shiftedPositiveFlowMap_measurable R s)
    (fun _ => NaturalClockFactorization.fullPastFlow_indep_futureFlow R s)

theorem futureFields_law_eq (R : Rates) (n : ℕ) (s : ℝ≥0) :
    (NaturalIndependentPaths.law R n).map (futureFields R n s) =
      (NaturalIndependentPaths.law R n).map (zeroFields R n) := by
  change (Measure.pi (fun _ : Fin n => law R)).map (fun ω i => shiftedPositiveFlowMap R s (ω i)) =
    (Measure.pi (fun _ : Fin n => law R)).map (fun ω i => positiveFlowMap R (ω i))
  rw [
    Measure.pi_map_pi (fun _ => (shiftedPositiveFlowMap_measurable R s).aemeasurable),
    Measure.pi_map_pi (fun _ => (positiveFlowMap_measurable R).aemeasurable)]
  congr 1
  funext i
  exact NaturalFlowStationarity.positiveFlowMap_stationary R s.2

/-- Read a complete fixed-row future path from the actual future flow field. -/
def futurePaths {n : ℕ} (z : Fin n → ℤ) (F : FutureSpace n) : Fin n → ℝ≥0 → ℤ :=
  fun i u => F i 0 u (z i)

theorem futurePaths_measurable {n : ℕ} (z : Fin n → ℤ) : Measurable (futurePaths z) :=
  Measurable.of_eval fun i => Measurable.of_eval fun u =>
    (measurable_pi_apply (z i)).comp ((measurable_pi_apply u).comp
      ((measurable_pi_apply (0 : ℝ≥0)).comp (measurable_pi_apply i)))

/-- Complete fixed-row future noncollision and endpoint observation. -/
def futureEvent {n : ℕ} (t : ℝ≥0) (z y : Fin n → ℤ) : Set (FutureSpace n) :=
  futurePaths z ⁻¹' killedObservation t y

theorem measurableSet_futureEvent {n : ℕ} (t : ℝ≥0) (z y : Fin n → ℤ) :
    MeasurableSet (futureEvent t z y) := (futurePaths_measurable z) (measurableSet_killedObservation t y)

/-- Actual future killed probability, with no desired transition-law input. -/
theorem futureEvent_mass {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hN : NaturalHalfLine R) (n : ℕ) (s t : ℝ≥0) (z y : Chamber R.lattice n) :
    NaturalIndependentPaths.law R n ((futureFields R n s) ⁻¹'
      futureEvent t (UnboundedKilledPaths.chamberIntegers z) (UnboundedKilledPaths.chamberIntegers y)) =
      ENNReal.ofReal (kmDet R false t z y) := by
  have he := congrArg (fun μ : Measure (FutureSpace n) => μ
    (futureEvent t (UnboundedKilledPaths.chamberIntegers z) (UnboundedKilledPaths.chamberIntegers y)))
    (futureFields_law_eq R n s)
  rw [Measure.map_apply (futureFields_measurable R n s) (measurableSet_futureEvent t _ _),
    Measure.map_apply (zeroFields_measurable R n) (measurableSet_futureEvent t _ _)] at he
  rw [he,← UnboundedKilledPaths.killedPathLaw_eq_kmDet hR hL hN n t t.2 z y]
  rw [NaturalIndependentPaths.killedPathLaw_apply R _ t _
    (measurableSet_eq_fun (measurable_pi_apply (t : ℝ).toNNReal) measurable_const)]
  congr 1
  ext ω
  change (futurePaths (UnboundedKilledPaths.chamberIntegers z) (zeroFields R n ω) ∈ killedObservation t _) ↔ _
  simp only [futurePaths,zeroFields,positiveFlowMap,NNReal.coe_zero,
    killedObservation,NaturalIndependentPaths.survival,NaturalIndependentPaths.pathMap,
    Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,
    Real.coe_toNNReal t t.2]
  rw [← UnboundedKilledPaths.chamberNaturals_cast hL z]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro q
  apply imp_congr_right
  intro hq
  simp only [Real.coe_toNNReal _ hq]
  rfl


/-- Coordinate-first original independent paths, without modification. -/
def rawPaths (R : Rates) {n : ℕ} (a : Fin n → ℕ) (ω : NaturalIndependentPaths.Sample n) :
    Fin n → ℝ≥0 → ℤ := fun i u => NaturalIndependentPaths.process R a u ω i

theorem rawObservation_iff (R : Rates) {n : ℕ} (a : Fin n → ℕ)
    (t : ℝ) (ht : 0 ≤ t) (y : Fin n → ℤ) (ω : NaturalIndependentPaths.Sample n) :
    rawPaths R a ω ∈ killedObservation t y ↔
      NaturalIndependentPaths.process R a t ω = y ∧ ω ∈ NaturalIndependentPaths.survival R a t := by
  simp only [rawPaths,killedObservation,NaturalIndependentPaths.survival,Set.mem_ofPred_eq,
    Real.coe_toNNReal t ht]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro q
  apply imp_congr_right
  intro hq
  simp only [Real.coe_toNNReal _ hq]

/-- Observable past paths are clamped to the deterministic cut only outside
its observation interval. This is a function of the actual full past field. -/
def pastPaths {n : ℕ} (s : ℝ≥0) (a : Fin n → ℤ) (P : PastSpace n s) : Fin n → ℝ≥0 → ℤ :=
  fun i u => P i ⟨0,s.2⟩ ⟨min (u : ℝ) s,min_le_right _ _⟩ (a i)

theorem pastPaths_measurable {n : ℕ} (s : ℝ≥0) (a : Fin n → ℤ) : Measurable (pastPaths s a) :=
  Measurable.of_eval fun i => Measurable.of_eval fun u =>
    (measurable_pi_apply (a i)).comp
      ((measurable_pi_apply (⟨min (u : ℝ) s,min_le_right _ _⟩ : FullPastTime s)).comp
        ((measurable_pi_apply (⟨0,s.2⟩ : FullPastTime s)).comp (measurable_pi_apply i)))

def pastEvent {n : ℕ} (s : ℝ≥0) (a z : Fin n → ℤ) : Set (PastSpace n s) :=
  pastPaths s a ⁻¹' killedObservation s z

theorem measurableSet_pastEvent {n : ℕ} (s : ℝ≥0) (a z : Fin n → ℤ) :
    MeasurableSet (pastEvent s a z) := (pastPaths_measurable s a) (measurableSet_killedObservation s z)

theorem pastEvent_fields_iff (R : Rates) {n : ℕ} (s : ℝ≥0) (a : Fin n → ℕ)
    (z : Fin n → ℤ) (ω : NaturalIndependentPaths.Sample n) :
    pastFields R n s ω ∈ pastEvent s (fun i => (a i : ℤ)) z ↔
      rawPaths R a ω ∈ killedObservation s z := by
  apply killedObservation_congr s.2
  intro u hu i
  change flow R 0 (min (u : ℝ) s) (a i) (ω i) = flow R 0 u (a i) (ω i)
  exact congrArg (fun v : ℝ => flow R 0 v (a i) (ω i)) (min_eq_left hu)

theorem ae_process_some_iff_pastEvent {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ) (s : ℝ≥0)
    (x z : Chamber R.lattice n) :
    ∀ᵐ ω ∂NaturalIndependentPaths.law R n,
      NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) s ω =
        some (NaturalKilledProcess.chamberLive hL z) ↔
      pastFields R n s ω ∈ pastEvent s (UnboundedKilledPaths.chamberIntegers x)
        (UnboundedKilledPaths.chamberIntegers z) := by
  filter_upwards [NaturalKilledProcess.ae_underlying_eq R hR hL hN (UnboundedKilledPaths.chamberNaturals x),
    NaturalKilledProcess.ae_survival_eq_original R hR hL hN (UnboundedKilledPaths.chamberNaturals x)] with ω he hs
  rw [← UnboundedKilledPaths.chamberNaturals_cast hL x,
    pastEvent_fields_iff R s _ _ ω,rawObservation_iff R _ s s.2 _ ω,
    NaturalKilledProcess.process_eq_some_iff,he s,hs s s.2]
  rfl


/-- On a single common event the modified killed process is literally the
original row endpoint together with closed-real-time chamber survival. -/
theorem ae_process_some_iff_all {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n : ℕ} (a : Fin n → ℕ) :
    ∀ᵐ ω ∂NaturalIndependentPaths.law R n, ∀ t : ℝ, 0 ≤ t → ∀ y : NaturalKilledProcess.Live n,
      (NaturalKilledProcess.process R a t ω = some y ↔
        NaturalIndependentPaths.process R a t ω = y.val ∧
          ∀ u, 0 ≤ u → u ≤ t → StrictMono (NaturalIndependentPaths.process R a u ω)) := by
  filter_upwards [NaturalKilledProcess.ae_underlying_eq R hR hL hN a,
    NaturalKilledProcess.ae_survival_eq_original R hR hL hN a,
    NaturalIndependentPaths.ae_path_properties R hR hL hN a] with ω he hs hp t ht y
  rw [NaturalKilledProcess.process_eq_some_iff,he t,hs t ht,
    NaturalIndependentPaths.survival_iff_of_cadlag R a t ht ω (fun i => (hp i).2.2)]

/-- Fixed future observations test every real time of the future interval,
including its initial and terminal points. -/
theorem ae_futureEvent_iff_all {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (n : ℕ) (s t : ℝ≥0) (z y : Chamber R.lattice n) :
    ∀ᵐ ω ∂NaturalIndependentPaths.law R n,
      futureFields R n s ω ∈ futureEvent t (UnboundedKilledPaths.chamberIntegers z)
        (UnboundedKilledPaths.chamberIntegers y) ↔
      (fun i => flow R s ((s : ℝ)+t) (UnboundedKilledPaths.chamberIntegers z i) (ω i)) =
        UnboundedKilledPaths.chamberIntegers y ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ t → StrictMono
        (fun i => flow R s ((s : ℝ)+u) (UnboundedKilledPaths.chamberIntegers z i) (ω i)) := by
  have hp : ∀ᵐ ω ∂NaturalIndependentPaths.law R n, ∀ i,
      IsCadlag (fun u : ℝ => flow R s ((s : ℝ)+u) (UnboundedKilledPaths.chamberNaturals z i) (ω i)) := by
    apply ae_all_iff.mpr
    intro i
    have h := (measurePreserving_eval (fun _ : Fin n => law R) i).quasiMeasurePreserving.ae
      (NaturalFlowStationarity.ae_relative_path_properties R hR hL hN s)
    filter_upwards [h] with ω hω
    exact (hω (UnboundedKilledPaths.chamberNaturals z i)).2.2
  filter_upwards [hp] with ω hω
  have hc : IsRightContinuous (fun u : ℝ => fun i =>
      flow R s ((s : ℝ)+u) (UnboundedKilledPaths.chamberIntegers z i) (ω i)) := by
    intro u
    apply continuousWithinAt_pi.mpr
    intro i
    rw [← congrFun (UnboundedKilledPaths.chamberNaturals_cast hL z) i]
    exact (hω i).isRightContinuous u
  have h := UnboundedKilledPaths.observation_iff StrictMono _ hc t t.2
    (UnboundedKilledPaths.chamberIntegers y)
  simpa only [futureEvent,Set.mem_preimage,futurePaths,futureFields,shiftedPositiveFlowMap,
    NNReal.coe_zero,add_zero,UnboundedKilledPaths.observation,killedObservation,Set.mem_ofPred_eq] using h

/-- Actual closed-time survival concatenates at the deterministic cut,
using the proved proper-flow composition rather than an endpoint semigroup. -/
theorem ae_cut_event {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (n : ℕ) (s t : ℝ≥0) (x z y : Chamber R.lattice n) :
    ∀ᵐ ω ∂NaturalIndependentPaths.law R n,
      (NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) s ω =
          some (NaturalKilledProcess.chamberLive hL z) ∧
        NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) ((s : ℝ)+t) ω =
          some (NaturalKilledProcess.chamberLive hL y)) ↔
      (pastFields R n s ω ∈ pastEvent s (UnboundedKilledPaths.chamberIntegers x)
          (UnboundedKilledPaths.chamberIntegers z) ∧
        futureFields R n s ω ∈ futureEvent t (UnboundedKilledPaths.chamberIntegers z)
          (UnboundedKilledPaths.chamberIntegers y)) := by
  have hg : ∀ᵐ ω ∂NaturalIndependentPaths.law R n, ∀ i,
      NaturalNonnegativeFlow.NonnegativeGood R (ω i) := ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => law R) i).quasiMeasurePreserving.ae
      (NaturalNonnegativeFlow.ae_nonnegativeGood R hR hL hN)
  filter_upwards [hg, ae_process_some_iff_all hR hL hN (UnboundedKilledPaths.chamberNaturals x),
    ae_process_some_iff_pastEvent hR hL hN n s x z,
    ae_futureEvent_iff_all hR hL hN n s t z y] with ω hg hp hPast hFuture
  rw [← hPast]
  apply and_congr_right
  intro hz
  have hzs := (hp s s.2 (NaturalKilledProcess.chamberLive hL z)).mp hz
  rw [hp ((s : ℝ)+t) (add_nonneg s.2 t.2) (NaturalKilledProcess.chamberLive hL y),hFuture]
  have he (u : ℝ) (hu : 0 ≤ u) : NaturalIndependentPaths.process R
      (UnboundedKilledPaths.chamberNaturals x) ((s : ℝ)+u) ω =
      (fun i => flow R s ((s : ℝ)+u) (UnboundedKilledPaths.chamberIntegers z i) (ω i)) := by
    funext i
    change flow R 0 ((s : ℝ)+u) _ (ω i) = _
    rw [NaturalNonnegativeFlow.flow_comp (hg i) (s := 0) (u := (s : ℝ))
      (t := (s : ℝ)+u) le_rfl s.2 (le_add_of_nonneg_right hu)]
    congr 1
    exact congrFun hzs.1 i
  rw [← he t t.2]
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
      have hdiff : u-(s : ℝ) ≤ t := by linarith
      have hh := hfuture (u-(s : ℝ)) hsu hdiff
      rw [← he (u-(s : ℝ)) hsu] at hh
      simpa only [add_sub_cancel] using hh


/-- Deterministic-cut live Markov factorization against every measurable
event of the actual full past flow field. Null-set regularization is handled
by the proved event equalities, not by assuming its hull is adapted. -/
theorem past_event_live_bridge {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (n : ℕ) (s t : ℝ≥0) (x z y : Chamber R.lattice n)
    (A : Set (PastSpace n s)) (hA : MeasurableSet A) :
    NaturalIndependentPaths.law R n {ω | pastFields R n s ω ∈ A ∧
      NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) s ω =
        some (NaturalKilledProcess.chamberLive hL z) ∧
      NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) ((s : ℝ)+t) ω =
        some (NaturalKilledProcess.chamberLive hL y)} =
    NaturalIndependentPaths.law R n {ω | pastFields R n s ω ∈ A ∧
      NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) s ω =
        some (NaturalKilledProcess.chamberLive hL z)} * ENNReal.ofReal (kmDet R false t z y) := by
  let B := A ∩ pastEvent s (UnboundedKilledPaths.chamberIntegers x) (UnboundedKilledPaths.chamberIntegers z)
  let C := futureEvent t (UnboundedKilledPaths.chamberIntegers z) (UnboundedKilledPaths.chamberIntegers y)
  have hB : MeasurableSet B := hA.inter (measurableSet_pastEvent s _ _)
  have hC : MeasurableSet C := measurableSet_futureEvent t _ _
  calc
    _ = NaturalIndependentPaths.law R n ((pastFields R n s) ⁻¹' B ∩ (futureFields R n s) ⁻¹' C) := by
      apply measure_congr
      filter_upwards [ae_cut_event hR hL hN n s t x z y] with ω hω
      apply propext
      change (_ ∧ (_ ∧ _)) ↔ ((_ ∧ _) ∧ _)
      rw [hω]
      exact and_assoc.symm
    _ = NaturalIndependentPaths.law R n ((pastFields R n s) ⁻¹' B) *
        NaturalIndependentPaths.law R n ((futureFields R n s) ⁻¹' C) :=
      (pastFields_indep_futureFields R n s).measure_inter_preimage_eq_mul B C hB hC
    _ = _ := by
      rw [futureEvent_mass hR hL hN n s t z y]
      congr 1
      apply measure_congr
      filter_upwards [ae_process_some_iff_pastEvent hR hL hN n s x z] with ω hω
      apply propext
      exact and_congr_right (fun _ => hω.symm)

/-- Actual one-time live mass in sample-space form. -/
theorem process_live_endpoint {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (n : ℕ) (t : ℝ≥0) (x y : Chamber R.lattice n) :
    NaturalIndependentPaths.law R n {ω |
      NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) t ω =
        some (NaturalKilledProcess.chamberLive hL y)} = ENNReal.ofReal (kmDet R false t x y) := by
  have h := NaturalKilledProcess.pathLaw_live_endpoint hR hL hN n t t.2 x y
  rw [NaturalKilledProcess.pathLaw,Measure.map_apply (NaturalKilledProcess.pathMap_measurable R _)
    (measurableSet_eq_fun (measurable_pi_apply (t : ℝ)) measurable_const)] at h
  exact h

/-- Actual two-time killed live distribution, obtained from the independent
future path field and full-interval survival concatenation. -/
theorem two_time_live_mass {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (n : ℕ) (s t : ℝ≥0) (x z y : Chamber R.lattice n) :
    NaturalIndependentPaths.law R n {ω |
      NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) s ω =
        some (NaturalKilledProcess.chamberLive hL z) ∧
      NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) ((s : ℝ)+t) ω =
        some (NaturalKilledProcess.chamberLive hL y)} =
      ENNReal.ofReal (kmDet R false s x z) * ENNReal.ofReal (kmDet R false t z y) := by
  simpa only [Set.mem_univ,true_and,process_live_endpoint hR hL hN n s x z] using
    past_event_live_bridge hR hL hN n s t x z y Set.univ MeasurableSet.univ


/-- A finite live history as an event in the actual full past field. -/
def pastHistory {R : Rates} {n : ℕ} (s : ℝ≥0) (x : Chamber R.lattice n)
    (times : ℕ → ℝ≥0) (a : ℕ → Chamber R.lattice n) (m : ℕ) : Set (PastSpace n s) :=
  {P | ∀ j : Fin (m+1), pastPaths s (UnboundedKilledPaths.chamberIntegers x) P ∈
    killedObservation (times j) (UnboundedKilledPaths.chamberIntegers (a j))}

theorem measurableSet_pastHistory {R : Rates} {n : ℕ} (s : ℝ≥0) (x : Chamber R.lattice n)
    (times : ℕ → ℝ≥0) (a : ℕ → Chamber R.lattice n) (m : ℕ) :
    MeasurableSet (pastHistory s x times a m) := by
  simp only [pastHistory,Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => (pastPaths_measurable s _)
    (measurableSet_killedObservation (times j) _)

/-- Literal finite live observations of the actual cemetery-valued process. -/
def history {R : Rates} (hL : R.lattice = .halfLine) {n : ℕ} (x : Chamber R.lattice n)
    (times : ℕ → ℝ≥0) (a : ℕ → Chamber R.lattice n) (m : ℕ) :
    Set (NaturalIndependentPaths.Sample n) :=
  {ω | ∀ j : Fin (m+1), NaturalKilledProcess.process R
    (UnboundedKilledPaths.chamberNaturals x) (times j) ω = some (NaturalKilledProcess.chamberLive hL (a j))}

theorem ae_history_iff_pastHistory {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n : ℕ} (x : Chamber R.lattice n)
    (times : ℕ → ℝ≥0) (a : ℕ → Chamber R.lattice n) (m : ℕ) (s : ℝ≥0)
    (hs : ∀ j : Fin (m+1), times j ≤ s) :
    ∀ᵐ ω ∂NaturalIndependentPaths.law R n,
      ω ∈ history hL x times a m ↔ pastFields R n s ω ∈ pastHistory s x times a m := by
  filter_upwards [NaturalKilledProcess.ae_underlying_eq R hR hL hN (UnboundedKilledPaths.chamberNaturals x),
    NaturalKilledProcess.ae_survival_eq_original R hR hL hN (UnboundedKilledPaths.chamberNaturals x)] with ω he hsurv
  apply forall_congr'
  intro j
  have hob : pastPaths s (UnboundedKilledPaths.chamberIntegers x) (pastFields R n s ω) ∈
      killedObservation (times j) (UnboundedKilledPaths.chamberIntegers (a j)) ↔
      rawPaths R (UnboundedKilledPaths.chamberNaturals x) ω ∈
        killedObservation (times j) (UnboundedKilledPaths.chamberIntegers (a j)) := by
    apply killedObservation_congr (times j).2
    intro u hu i
    have hus : (u : ℝ) ≤ s := hu.trans (by exact_mod_cast hs j)
    change flow R 0 (min (u : ℝ) s) (UnboundedKilledPaths.chamberIntegers x i) (ω i) =
      flow R 0 u (UnboundedKilledPaths.chamberNaturals x i) (ω i)
    rw [congrFun (UnboundedKilledPaths.chamberNaturals_cast hL x) i]
    exact congrArg (fun v : ℝ => flow R 0 v (UnboundedKilledPaths.chamberIntegers x i) (ω i)) (min_eq_left hus)
  rw [hob,rawObservation_iff R _ (times j) (times j).2 _ ω,
    NaturalKilledProcess.process_eq_some_iff,he (times j),hsurv (times j) (times j).2]
  rfl

theorem history_succ_iff {R : Rates} (hL : R.lattice = .halfLine) {n : ℕ}
    (x : Chamber R.lattice n) (times : ℕ → ℝ≥0) (a : ℕ → Chamber R.lattice n)
    (m : ℕ) (ω : NaturalIndependentPaths.Sample n) :
    ω ∈ history hL x times a (m+1) ↔ ω ∈ history hL x times a m ∧
      NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) (times (m+1)) ω =
        some (NaturalKilledProcess.chamberLive hL (a (m+1))) := by
  change (∀ j : Fin ((m+1)+1), _) ↔ (∀ j : Fin (m+1), _) ∧ _
  exact Fin.forall_fin_succ'

/-- Finite histories factor at their last deterministic observation time. -/
theorem history_mass_succ {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n : ℕ} (x : Chamber R.lattice n)
    (times : ℕ → ℝ≥0) (hmono : Monotone times) (a : ℕ → Chamber R.lattice n) (m : ℕ) :
    NaturalIndependentPaths.law R n (history hL x times a (m+1)) =
      NaturalIndependentPaths.law R n (history hL x times a m) *
        ENNReal.ofReal (kmDet R false ((times (m+1) : ℝ)-times m) (a m) (a (m+1))) := by
  let s := times m
  let t := times (m+1)-times m
  have hst : s+t = times (m+1) := add_tsub_cancel_of_le (hmono (Nat.le_succ m))
  have hb (j : Fin (m+1)) : times j ≤ s := hmono (by have := j.isLt; omega)
  have h := past_event_live_bridge hR hL hN n s t x (a m) (a (m+1))
    (pastHistory s x times a m) (measurableSet_pastHistory s x times a m)
  have he : ∀ᵐ ω ∂NaturalIndependentPaths.law R n,
      (pastFields R n s ω ∈ pastHistory s x times a m ∧
        NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) s ω =
          some (NaturalKilledProcess.chamberLive hL (a m))) ↔ ω ∈ history hL x times a m := by
    filter_upwards [ae_history_iff_pastHistory hR hL hN x times a m s hb] with ω hω
    rw [← hω]
    exact ⟨fun hh => hh.1,fun hh => ⟨hh,hh ⟨m,Nat.lt_succ_self m⟩⟩⟩
  have hright : NaturalIndependentPaths.law R n {ω | pastFields R n s ω ∈ pastHistory s x times a m ∧
      NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) s ω =
        some (NaturalKilledProcess.chamberLive hL (a m))} =
      NaturalIndependentPaths.law R n (history hL x times a m) :=
    measure_congr (he.mono fun _ hω => propext hω)
  have hleft : NaturalIndependentPaths.law R n {ω | pastFields R n s ω ∈ pastHistory s x times a m ∧
      NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) s ω =
        some (NaturalKilledProcess.chamberLive hL (a m)) ∧
      NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) ((s : ℝ)+t) ω =
        some (NaturalKilledProcess.chamberLive hL (a (m+1)))} =
      NaturalIndependentPaths.law R n (history hL x times a (m+1)) := by
    apply measure_congr
    filter_upwards [he] with ω hω
    apply propext
    rw [history_succ_iff]
    have htime : (s : ℝ)+t = (times (m+1) : ℝ) := by exact_mod_cast hst
    rw [htime]
    exact and_assoc.symm.trans (and_congr_left (fun _ => hω))
  rw [hleft,hright] at h
  have hdiff : (t : ℝ) = (times (m+1) : ℝ)-times m := NNReal.coe_sub (hmono (Nat.le_succ m))
  simpa only [hdiff] using h

/-- Actual live killed finite-dimensional distributions. The initial factor
and every observation edge are literal source KM determinants. -/
theorem history_mass {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n : ℕ} (x : Chamber R.lattice n)
    (times : ℕ → ℝ≥0) (hmono : Monotone times) (a : ℕ → Chamber R.lattice n) (m : ℕ) :
    NaturalIndependentPaths.law R n (history hL x times a m) =
      ENNReal.ofReal (kmDet R false (times 0) x (a 0)) *
        ∏ j ∈ Finset.range m, ENNReal.ofReal
          (kmDet R false ((times (j+1) : ℝ)-times j) (a j) (a (j+1))) := by
  induction m with
  | zero =>
    have he : history hL x times a 0 = {ω | NaturalKilledProcess.process R
        (UnboundedKilledPaths.chamberNaturals x) (times 0) ω =
          some (NaturalKilledProcess.chamberLive hL (a 0))} := by
      ext ω
      change (∀ j : Fin 1, _) ↔ _
      exact Fin.forall_fin_one
    rw [he,process_live_endpoint hR hL hN n (times 0) x (a 0)]
    simp only [Finset.range_zero,Finset.prod_empty,mul_one]
  | succ m ih =>
    rw [history_mass_succ hR hL hN x times hmono a m,ih,Finset.prod_range_succ,mul_assoc]


/-- The standard finite-index live FDD, on the actual killed evaluation-path
probability law. Empty particle rows and repeated observation times are included. -/
theorem pathLaw_fdd_live {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n m : ℕ}
    (x : Chamber R.lattice n) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m+1) → Chamber R.lattice n) :
    NaturalKilledProcess.pathLaw R (UnboundedKilledPaths.chamberNaturals x)
      {f | ∀ j : Fin (m+1), f (times j) = some (NaturalKilledProcess.chamberLive hL (a j))} =
    ENNReal.ofReal (kmDet R false (times 0) x (a 0)) *
      ∏ j : Fin m, ENNReal.ofReal (kmDet R false
        ((times j.succ : ℝ)-times j.castSucc) (a j.castSucc) (a j.succ)) := by
  let c : ℕ → Fin (m+1) := fun j => ⟨min j m,by omega⟩
  have hc : Monotone c := fun i j hij => by
    change min i m ≤ min j m
    exact min_le_min_right m hij
  let T := times ∘ c
  let b := a ∘ c
  have h := history_mass hR hL hN x T (hmono.comp hc) b m
  have hleft : NaturalIndependentPaths.law R n (history hL x T b m) =
      NaturalKilledProcess.pathLaw R (UnboundedKilledPaths.chamberNaturals x)
        {f | ∀ j : Fin (m+1), f (times j) = some (NaturalKilledProcess.chamberLive hL (a j))} := by
    rw [NaturalKilledProcess.pathLaw,Measure.map_apply (NaturalKilledProcess.pathMap_measurable R _)
      (by
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun j => measurableSet_eq_fun
          (show Measurable (fun f : ℝ → NaturalKilledProcess.State n => f (times j)) from measurable_pi_apply _)
          measurable_const)]
    congr 1
    ext ω
    apply forall_congr'
    intro j
    have hj : c j = j := Fin.ext (min_eq_left (by have := j.isLt; omega))
    simp only [NaturalKilledProcess.pathMap,T,b,Function.comp_apply,hj]
  rw [hleft] at h
  have h0 : c 0 = 0 := Fin.ext (min_eq_left (Nat.zero_le m))
  have hp : (∏ j ∈ Finset.range m, ENNReal.ofReal
      (kmDet R false ((T (j+1) : ℝ)-T j) (b j) (b (j+1)))) =
      ∏ j : Fin m, ENNReal.ofReal (kmDet R false
        ((times j.succ : ℝ)-times j.castSucc) (a j.castSucc) (a j.succ)) := by
    rw [← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro j _
    have hj : c j = j.castSucc := Fin.ext (min_eq_left (Nat.le_of_lt j.isLt))
    have hj1 : c (j+1) = j.succ := Fin.ext (min_eq_left (by have := j.isLt; omega))
    simp only [T,b,Function.comp_apply,hj,hj1]
  rw [hp] at h
  simpa only [T,b,Function.comp_apply,h0] using h

/-- The same live FDD on the genuine càdlàg path-space probability law. -/
theorem cadlagLaw_fdd_live {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n m : ℕ}
    (x : Chamber R.lattice n) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m+1) → Chamber R.lattice n) :
    NaturalKilledProcess.cadlagLaw R (UnboundedKilledPaths.chamberNaturals x)
      {f | ∀ j : Fin (m+1), PathSpace.eval (times j) f = some (NaturalKilledProcess.chamberLive hL (a j))} =
    ENNReal.ofReal (kmDet R false (times 0) x (a 0)) *
      ∏ j : Fin m, ENNReal.ofReal (kmDet R false
        ((times j.succ : ℝ)-times j.castSucc) (a j.castSucc) (a j.succ)) := by
  rw [← pathLaw_fdd_live hR hL hN x times hmono a,← NaturalKilledProcess.cadlagLaw_map_coe]
  rw [Measure.map_apply measurable_subtype_coe
    (by
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun j => measurableSet_eq_fun
          (show Measurable (fun f : ℝ → NaturalKilledProcess.State n => f (times j)) from measurable_pi_apply _)
          measurable_const)]
  rfl


/-- Any later live terminal endpoint factors from the whole finite live
history at its last observation. This is the deterministic-cut path Markov
identity needed for finite-horizon terminal-density transforms. -/
theorem history_endpoint_bridge {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n : ℕ} (x : Chamber R.lattice n)
    (times : ℕ → ℝ≥0) (hmono : Monotone times) (a : ℕ → Chamber R.lattice n)
    (m : ℕ) (T : ℝ≥0) (hT : times m ≤ T) (y : Chamber R.lattice n) :
    NaturalIndependentPaths.law R n {ω | ω ∈ history hL x times a m ∧
      NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) T ω =
        some (NaturalKilledProcess.chamberLive hL y)} =
      NaturalIndependentPaths.law R n (history hL x times a m) *
        ENNReal.ofReal (kmDet R false ((T : ℝ)-times m) (a m) y) := by
  let s := times m
  let t := T-times m
  have hst : s+t = T := add_tsub_cancel_of_le hT
  have hb (j : Fin (m+1)) : times j ≤ s := hmono (by have := j.isLt; omega)
  have h := past_event_live_bridge hR hL hN n s t x (a m) y
    (pastHistory s x times a m) (measurableSet_pastHistory s x times a m)
  have he : ∀ᵐ ω ∂NaturalIndependentPaths.law R n,
      (pastFields R n s ω ∈ pastHistory s x times a m ∧
        NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) s ω =
          some (NaturalKilledProcess.chamberLive hL (a m))) ↔ ω ∈ history hL x times a m := by
    filter_upwards [ae_history_iff_pastHistory hR hL hN x times a m s hb] with ω hω
    rw [← hω]
    exact ⟨fun hh => hh.1,fun hh => ⟨hh,hh ⟨m,Nat.lt_succ_self m⟩⟩⟩
  have hr : NaturalIndependentPaths.law R n {ω | pastFields R n s ω ∈ pastHistory s x times a m ∧
      NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) s ω =
        some (NaturalKilledProcess.chamberLive hL (a m))} =
      NaturalIndependentPaths.law R n (history hL x times a m) :=
    measure_congr (he.mono fun _ hω => propext hω)
  have hl : NaturalIndependentPaths.law R n {ω | pastFields R n s ω ∈ pastHistory s x times a m ∧
      NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) s ω =
        some (NaturalKilledProcess.chamberLive hL (a m)) ∧
      NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) ((s : ℝ)+t) ω =
        some (NaturalKilledProcess.chamberLive hL y)} =
      NaturalIndependentPaths.law R n {ω | ω ∈ history hL x times a m ∧
        NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) T ω =
          some (NaturalKilledProcess.chamberLive hL y)} := by
    apply measure_congr
    filter_upwards [he] with ω hω
    apply propext
    have htime : (s : ℝ)+t = (T : ℝ) := by exact_mod_cast hst
    rw [htime]
    exact and_assoc.symm.trans (and_congr_left (fun _ => hω))
  rw [hl,hr] at h
  have hdiff : (t : ℝ) = (T : ℝ)-times m := NNReal.coe_sub hT
  simpa only [hdiff] using h

/-- Actual live endpoint Chapman--Kolmogorov, proved by partitioning the
constructed killed paths at the deterministic cut and using the path bridge. -/
theorem kmDet_comp {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (n : ℕ) (s t : ℝ≥0) (x y : Chamber R.lattice n) :
    (∑' z : Chamber R.lattice n, ENNReal.ofReal (kmDet R false s x z) *
      ENNReal.ofReal (kmDet R false t z y)) = ENNReal.ofReal (kmDet R false ((s : ℝ)+t) x y) := by
  let A := fun z : Chamber R.lattice n => {ω : NaturalIndependentPaths.Sample n |
    NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) s ω =
      some (NaturalKilledProcess.chamberLive hL z) ∧
    NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) ((s : ℝ)+t) ω =
      some (NaturalKilledProcess.chamberLive hL y)}
  have hm (z : Chamber R.lattice n) : MeasurableSet (A z) :=
    (measurableSet_eq_fun (NaturalKilledProcess.process_measurable R _ s) measurable_const).inter
      (measurableSet_eq_fun (NaturalKilledProcess.process_measurable R _ ((s : ℝ)+t)) measurable_const)
  have hd : Pairwise (fun z w : Chamber R.lattice n => Disjoint (A z) (A w)) := by
    intro z w hzw
    apply Set.disjoint_left.mpr
    intro ω hz hw
    exact hzw (NaturalKilledProcess.chamberLive_injective hL n (Option.some.inj (hz.1.symm.trans hw.1)))
  have hu : (⋃ z, A z) = {ω : NaturalIndependentPaths.Sample n |
      NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) ((s : ℝ)+t) ω =
        some (NaturalKilledProcess.chamberLive hL y)} := by
    ext ω
    constructor
    · intro h
      obtain ⟨z,hz⟩ := Set.mem_iUnion.mp h
      exact hz.2
    · intro h
      change NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) ((s : ℝ)+t) ω =
        some (NaturalKilledProcess.chamberLive hL y) at h
      have hn : NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) s ω ≠ none := by
        intro hn
        have hf := NaturalKilledProcess.process_absorbing R (UnboundedKilledPaths.chamberNaturals x) ω
          (le_add_of_nonneg_right t.2) hn
        exact Option.some_ne_none _ (h.symm.trans hf)
      cases he : NaturalKilledProcess.process R (UnboundedKilledPaths.chamberNaturals x) s ω with
      | none => exact (hn he).elim
      | some z =>
        apply Set.mem_iUnion.mpr
        exact ⟨NaturalKilledProcess.liveChamber hL z,by
          simp only [A,Set.mem_ofPred_eq,NaturalKilledProcess.chamberLive_liveChamber,he,h,and_self]⟩
  calc
    _ = ∑' z : Chamber R.lattice n, NaturalIndependentPaths.law R n (A z) := by
      apply tsum_congr
      intro z
      exact (two_time_live_mass hR hL hN n s t x z y).symm
    _ = _ := by
      rw [← measure_iUnion hd hm,hu]
      exact process_live_endpoint hR hL hN n (s+t) x y

#print axioms pi_indep_vectors
#print axioms futureEvent_mass
#print axioms ae_cut_event
#print axioms past_event_live_bridge
#print axioms history_mass
#print axioms pathLaw_fdd_live
#print axioms cadlagLaw_fdd_live
#print axioms history_endpoint_bridge
#print axioms kmDet_comp
end KM.Graphical.NaturalKilledMarkov
