module
public import KM.Graphical.NaturalKilledMarkov

/-! The full cemetery transition law of the actual natural killed process.
The cemetery column is obtained from actual probability complements and
countable live-state partitions, not from a presumed Markov extension. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology
namespace KM.Graphical.NaturalKilledCemeteryMarkov
open NaturalKilledMarkov NaturalKilledProcess UnboundedKilledPaths IndependentFiniteLocality

/-- Explicit honest transition row: live KM entries, missing live mass sent
to the cemetery, and an absorbing cemetery row. -/
def kernel {R : Rates} (hL : R.lattice = .halfLine) {n : ℕ} (t : ℝ≥0)
    (z w : NaturalKilledProcess.State n) : ℝ≥0∞ :=
  match z,w with
  | none,none => 1
  | none,some _ => 0
  | some z,some w => ENNReal.ofReal (kmDet R false t (liveChamber hL z) (liveChamber hL w))
  | some z,none => 1 - ∑' y : Chamber R.lattice n,
      ENNReal.ofReal (kmDet R false t (liveChamber hL z) y)

/-- Actual whole-path law for every state, including a cemetery initial state. -/
def pathLaw {R : Rates} (hL : R.lattice = .halfLine) {n : ℕ} (z : NaturalKilledProcess.State n) : Measure (ℝ → NaturalKilledProcess.State n) :=
  match z with
  | none => Measure.dirac (fun _ => none)
  | some z => NaturalKilledProcess.pathLaw R (chamberNaturals (liveChamber hL z))

instance pathLaw_probability {R : Rates} (hL : R.lattice = .halfLine) {n : ℕ} (z : NaturalKilledProcess.State n) :
    IsProbabilityMeasure (pathLaw hL z) := by
  cases z <;> simp only [pathLaw] <;> infer_instance

/-- Every kernel entry is the actual endpoint probability of its path law. -/
theorem kernel_eq_pathLaw_endpoint {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n : ℕ}
    (t : ℝ≥0) (z w : NaturalKilledProcess.State n) : kernel hL t z w = pathLaw hL z {f | f t = w} := by
  cases z with
  | none =>
    cases w with
    | none => simp [kernel,pathLaw]
    | some w =>
      rw [kernel,pathLaw,Measure.dirac_apply' _
        (measurableSet_eq_fun (measurable_pi_apply (t : ℝ)) measurable_const)]
      simp
  | some z =>
    cases w with
    | none => exact (pathLaw_cemetery_eq_one_sub_tsum hR hL hN n t t.2 (liveChamber hL z)).symm
    | some w =>
      simpa only [kernel,pathLaw,chamberLive_liveChamber] using
        (pathLaw_live_endpoint hR hL hN n t t.2 (liveChamber hL z) (liveChamber hL w)).symm

/-- The explicitly defined complete transition rows are probabilities. -/
theorem kernel_tsum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n : ℕ}
    (t : ℝ≥0) (z : NaturalKilledProcess.State n) : (∑' w : NaturalKilledProcess.State n, kernel hL t z w) = 1 := by
  simp_rw [kernel_eq_pathLaw_endpoint hR hL hN]
  let A := fun w : NaturalKilledProcess.State n => {f : ℝ → NaturalKilledProcess.State n | f t = w}
  have hm (w : NaturalKilledProcess.State n) : MeasurableSet (A w) :=
    measurableSet_eq_fun (measurable_pi_apply (t : ℝ)) measurable_const
  have hd : Pairwise (fun v w : NaturalKilledProcess.State n => Disjoint (A v) (A w)) := by
    intro v w hvw
    apply Set.disjoint_left.mpr
    intro f hv hw
    exact hvw (hv.symm.trans hw)
  have hu : (⋃ w : NaturalKilledProcess.State n, A w) = Set.univ := by ext f; simp only [A,Set.mem_iUnion,Set.mem_ofPred_eq,Set.mem_univ,iff_true]; exact ⟨f t,rfl⟩
  rw [← measure_iUnion hd hm,hu,measure_univ]

/-- All live targets exhaust the complement of the cemetery. -/
theorem state_eq_none_iff {R : Rates} (hL : R.lattice = .halfLine) {n : ℕ} (w : NaturalKilledProcess.State n) :
    w = none ↔ ∀ y : Chamber R.lattice n, w ≠ some (chamberLive hL y) := by
  cases w with
  | none => simp
  | some w =>
    constructor
    · intro h
      exact (Option.some_ne_none _ h).elim
    · intro h
      exact (h (liveChamber hL w) (by rw [chamberLive_liveChamber])).elim

def futureCemetery {R : Rates} {n : ℕ} (t : ℝ≥0) (z : Chamber R.lattice n) :
    Set (FutureSpace n) := (⋃ y : Chamber R.lattice n,
      futureEvent t (chamberIntegers z) (chamberIntegers y))ᶜ

theorem measurableSet_futureCemetery {R : Rates} {n : ℕ} (t : ℝ≥0) (z : Chamber R.lattice n) :
    MeasurableSet (futureCemetery t z) :=
  (MeasurableSet.iUnion fun _y => measurableSet_futureEvent t _ _).compl

theorem chamberIntegers_injective {R : Rates} (n : ℕ) :
    Function.Injective (@chamberIntegers R n) := by
  intro x y h
  apply Subtype.ext
  funext i
  apply Subtype.ext
  exact congrFun h i

/-- The actual independent future cemetery event has exactly the missing
live mass. Measurable probability complements justify the subtraction. -/
theorem futureCemetery_mass {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (n : ℕ) (s t : ℝ≥0) (z : Chamber R.lattice n) :
    NaturalIndependentPaths.law R n ((futureFields R n s) ⁻¹' futureCemetery t z) =
      1 - ∑' y : Chamber R.lattice n, ENNReal.ofReal (kmDet R false t z y) := by
  let A := fun y : Chamber R.lattice n => (futureFields R n s) ⁻¹'
    futureEvent t (chamberIntegers z) (chamberIntegers y)
  have hm (y : Chamber R.lattice n) : MeasurableSet (A y) :=
    (futureFields_measurable R n s) (measurableSet_futureEvent t _ _)
  have hd : Pairwise (fun y w : Chamber R.lattice n => Disjoint (A y) (A w)) := by
    intro y w hyw
    apply Set.disjoint_left.mpr
    intro ω hy hw
    have hey : (fun i => futurePaths (chamberIntegers z) (futureFields R n s ω) i (t : ℝ).toNNReal) =
        chamberIntegers y := hy.1
    have hew : (fun i => futurePaths (chamberIntegers z) (futureFields R n s ω) i (t : ℝ).toNNReal) =
        chamberIntegers w := hw.1
    exact hyw (chamberIntegers_injective n (hey.symm.trans hew))
  have he : (futureFields R n s) ⁻¹' futureCemetery t z = (⋃ y, A y)ᶜ := by
    ext ω
    simp only [futureCemetery,Set.mem_preimage,Set.mem_compl_iff,Set.mem_iUnion,A]
  rw [he,measure_compl (MeasurableSet.iUnion hm) (measure_ne_top _ _),measure_univ,measure_iUnion hd hm]
  congr 1
  exact tsum_congr (fun y => futureEvent_mass hR hL hN n s t z y)

/-- Full closed-time event factorization also holds for a terminal cemetery. -/
theorem ae_cut_cemetery_event {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (n : ℕ) (s t : ℝ≥0) (x z : Chamber R.lattice n) :
    ∀ᵐ ω ∂NaturalIndependentPaths.law R n,
      (process R (chamberNaturals x) s ω = some (chamberLive hL z) ∧
        process R (chamberNaturals x) ((s : ℝ)+t) ω = none) ↔
      (pastFields R n s ω ∈ pastEvent s (chamberIntegers x) (chamberIntegers z) ∧
        futureFields R n s ω ∈ futureCemetery t z) := by
  have ha := ae_all_iff.mpr (fun y : Chamber R.lattice n => ae_cut_event hR hL hN n s t x z y)
  filter_upwards [ha,ae_process_some_iff_pastEvent hR hL hN n s x z] with ω hω hp
  by_cases hz : process R (chamberNaturals x) s ω = some (chamberLive hL z)
  · have hP := hp.mp hz
    simp only [hz,hP,true_and]
    rw [state_eq_none_iff hL]
    simp only [futureCemetery,Set.mem_compl_iff,Set.mem_iUnion]
    rw [not_exists]
    apply forall_congr'
    intro y
    have hh := hω y
    simpa only [hz,hP,true_and] using not_congr hh
  · have hP : pastFields R n s ω ∉ pastEvent s (chamberIntegers x) (chamberIntegers z) := fun h => hz (hp.mpr h)
    simp only [hz,hP,false_and]

/-- The cemetery-target deterministic-cut bridge comes from independence
of whole clock fields and actual closed-time event factorization. -/
theorem past_event_cemetery_bridge {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (n : ℕ) (s t : ℝ≥0) (x z : Chamber R.lattice n)
    (A : Set (PastSpace n s)) (hA : MeasurableSet A) :
    NaturalIndependentPaths.law R n {ω | pastFields R n s ω ∈ A ∧
      process R (chamberNaturals x) s ω = some (chamberLive hL z) ∧
      process R (chamberNaturals x) ((s : ℝ)+t) ω = none} =
    NaturalIndependentPaths.law R n {ω | pastFields R n s ω ∈ A ∧
      process R (chamberNaturals x) s ω = some (chamberLive hL z)} *
        (1 - ∑' y : Chamber R.lattice n, ENNReal.ofReal (kmDet R false t z y)) := by
  let B := A ∩ pastEvent s (chamberIntegers x) (chamberIntegers z)
  let C := futureCemetery t z
  have hB : MeasurableSet B := hA.inter (measurableSet_pastEvent s _ _)
  have hC : MeasurableSet C := measurableSet_futureCemetery t z
  calc
    _ = NaturalIndependentPaths.law R n ((pastFields R n s) ⁻¹' B ∩ (futureFields R n s) ⁻¹' C) := by
      apply measure_congr
      filter_upwards [ae_cut_cemetery_event hR hL hN n s t x z] with ω hω
      apply propext
      change (_ ∧ (_ ∧ _)) ↔ ((_ ∧ _) ∧ _)
      rw [hω]
      exact and_assoc.symm
    _ = NaturalIndependentPaths.law R n ((pastFields R n s) ⁻¹' B) *
        NaturalIndependentPaths.law R n ((futureFields R n s) ⁻¹' C) :=
      (pastFields_indep_futureFields R n s).measure_inter_preimage_eq_mul B C hB hC
    _ = _ := by
      rw [futureCemetery_mass hR hL hN n s t z]
      congr 1
      apply measure_congr
      filter_upwards [ae_process_some_iff_pastEvent hR hL hN n s x z] with ω hω
      apply propext
      exact and_congr_right (fun _ => hω.symm)

/-- Full deterministic-cut Markov factorization, including both cemetery
initial and cemetery terminal states. -/
theorem past_event_bridge {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (n : ℕ) (s t : ℝ≥0) (x : Chamber R.lattice n) (z w : NaturalKilledProcess.State n)
    (A : Set (PastSpace n s)) (hA : MeasurableSet A) :
    NaturalIndependentPaths.law R n {ω | pastFields R n s ω ∈ A ∧
      process R (chamberNaturals x) s ω = z ∧ process R (chamberNaturals x) ((s : ℝ)+t) ω = w} =
    NaturalIndependentPaths.law R n {ω | pastFields R n s ω ∈ A ∧ process R (chamberNaturals x) s ω = z} *
      kernel hL t z w := by
  cases z with
  | none =>
    cases w with
    | none =>
      simp only [kernel,mul_one]
      congr 1
      ext ω
      exact and_congr_right fun _ =>
        ⟨fun h => h.1,fun h => ⟨h,process_absorbing R (chamberNaturals x) ω (le_add_of_nonneg_right t.2) h⟩⟩
    | some w =>
      simp only [kernel,mul_zero]
      apply measure_mono_null (t := ∅)
      · intro ω hω
        have hn := process_absorbing R (chamberNaturals x) ω (le_add_of_nonneg_right t.2) hω.2.1
        exact (Option.some_ne_none _ (hω.2.2.symm.trans hn)).elim
      · exact measure_empty
  | some z =>
    cases w with
    | none =>
      simpa only [chamberLive_liveChamber,kernel] using
        past_event_cemetery_bridge hR hL hN n s t x (liveChamber hL z) A hA
    | some w =>
      simpa only [chamberLive_liveChamber,kernel] using
        past_event_live_bridge hR hL hN n s t x (liveChamber hL z) (liveChamber hL w) A hA


/-- Countable rational plus terminal survival observation. -/
def observedSurvival {n : ℕ} (t : ℝ≥0) : Set (Fin n → ℝ≥0 → ℤ) :=
  {f | StrictMono (fun i => f i t) ∧ ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ t →
    StrictMono (fun i => f i (q : ℝ).toNNReal)}

theorem measurableSet_observedSurvival {n : ℕ} (t : ℝ≥0) : MeasurableSet (@observedSurvival n t) := by
  have he (u : ℝ≥0) : Measurable (fun f : Fin n → ℝ≥0 → ℤ => fun i => f i u) :=
    Measurable.of_eval fun i => (measurable_pi_apply u).comp (measurable_pi_apply i)
  have hs : Measurable (fun v : Fin n → ℤ => StrictMono v) := (Set.to_countable _).measurableSet.mem
  exact ((hs.comp (he t)).and (Measurable.forall fun q : ℚ => measurable_const.imp
    (measurable_const.imp (hs.comp (he (q : ℝ).toNNReal))))).setOf

/-- A literal killed-state observation of a coordinate-first evaluation path. -/
def observedProcess {n : ℕ} (t : ℝ≥0) (f : Fin n → ℝ≥0 → ℤ) : NaturalKilledProcess.State n :=
  if f ∈ observedSurvival t then pack (fun i => f i t) else none

theorem observedProcess_measurable {n : ℕ} (t : ℝ≥0) : Measurable (@observedProcess n t) := by
  have he : Measurable (fun f : Fin n → ℝ≥0 → ℤ => fun i => f i t) :=
    Measurable.of_eval fun i => (measurable_pi_apply t).comp (measurable_pi_apply i)
  exact ((measurable_of_countable pack).comp he).ite (measurableSet_observedSurvival t) measurable_const

theorem observedProcess_eq_some_iff {n : ℕ} (t : ℝ≥0) (f : Fin n → ℝ≥0 → ℤ) (y : Live n) :
    observedProcess t f = some y ↔ f ∈ killedObservation t y.val := by
  have ht : (t : ℝ).toNNReal = t := Real.toNNReal_coe
  by_cases hs : f ∈ observedSurvival t
  · simp only [observedProcess,hs,ite_true,pack_eq_some_iff]
    change _ ↔ _ ∧ _ ∧ _
    simp only [ht]
    exact ⟨fun he => ⟨he,hs⟩,fun he => he.1⟩
  · simp only [observedProcess,hs,ite_false]
    constructor
    · intro h
      exact (Option.some_ne_none _ h.symm).elim
    · intro h
      have hh : f ∈ observedSurvival t := by simpa only [observedSurvival,killedObservation,Set.mem_ofPred_eq,ht] using h.2
      exact (hs hh).elim

theorem state_ext {n : ℕ} (z w : NaturalKilledProcess.State n)
    (h : ∀ y : Live n, z = some y ↔ w = some y) : z = w := by
  cases z with
  | none =>
    cases w with
    | none => rfl
    | some w => exact (Option.some_ne_none _ ((h w).mpr rfl).symm).elim
  | some z => exact ((h z).mp rfl).symm

theorem observedProcess_congr {n : ℕ} (t : ℝ≥0) (f g : Fin n → ℝ≥0 → ℤ)
    (h : ∀ u : ℝ≥0, u ≤ t → ∀ i, f i u = g i u) : observedProcess t f = observedProcess t g := by
  apply state_ext
  intro y
  rw [observedProcess_eq_some_iff,observedProcess_eq_some_iff]
  exact killedObservation_congr t.2 (fun u hu i => h u (by exact_mod_cast hu) i) y.val

/-- Every nonnegative killed-state evaluation is an observable function of
the original independent paths, on a single actual probability-one event. -/
theorem ae_observedProcess_eq {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n : ℕ} (a : Fin n → ℕ) :
    ∀ᵐ ω ∂NaturalIndependentPaths.law R n, ∀ t : ℝ≥0,
      observedProcess t (rawPaths R a ω) = process R a t ω := by
  filter_upwards [ae_underlying_eq R hR hL hN a,ae_survival_eq_original R hR hL hN a] with ω he hs t
  have hr : rawPaths R a ω ∈ observedSurvival t ↔ ω ∈ NaturalIndependentPaths.survival R a t := by
    change (_ ∧ _) ↔ (_ ∧ _)
    apply and_congr_right
    intro _
    apply forall_congr'
    intro q
    apply imp_congr_right
    intro hq
    simp only [rawPaths,Real.coe_toNNReal _ hq]
  rw [observedProcess,process,he t,hs t t.2,← hr]
  rfl

/-- Actual finite histories, now allowing any cemetery pattern. -/
def history {R : Rates} {n : ℕ} (x : Chamber R.lattice n) (times : ℕ → ℝ≥0)
    (a : ℕ → NaturalKilledProcess.State n) (m : ℕ) : Set (NaturalIndependentPaths.Sample n) :=
  {ω | ∀ j : Fin (m+1), process R (chamberNaturals x) (times j) ω = a j}

def pastHistory {R : Rates} {n : ℕ} (s : ℝ≥0) (x : Chamber R.lattice n) (times : ℕ → ℝ≥0)
    (a : ℕ → NaturalKilledProcess.State n) (m : ℕ) : Set (PastSpace n s) :=
  {P | ∀ j : Fin (m+1), observedProcess (times j) (pastPaths s (chamberIntegers x) P) = a j}

theorem measurableSet_pastHistory {R : Rates} {n : ℕ} (s : ℝ≥0) (x : Chamber R.lattice n)
    (times : ℕ → ℝ≥0) (a : ℕ → NaturalKilledProcess.State n) (m : ℕ) :
    MeasurableSet (pastHistory s x times a m) := by
  simp only [pastHistory,Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_eq_fun
    ((observedProcess_measurable (times j)).comp (pastPaths_measurable s _)) measurable_const

theorem ae_history_iff_pastHistory {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n : ℕ} (x : Chamber R.lattice n)
    (times : ℕ → ℝ≥0) (a : ℕ → NaturalKilledProcess.State n) (m : ℕ) (s : ℝ≥0)
    (hs : ∀ j : Fin (m+1), times j ≤ s) :
    ∀ᵐ ω ∂NaturalIndependentPaths.law R n,
      ω ∈ history x times a m ↔ pastFields R n s ω ∈ pastHistory s x times a m := by
  filter_upwards [ae_observedProcess_eq hR hL hN (chamberNaturals x)] with ω hω
  apply forall_congr'
  intro j
  have he : observedProcess (times j) (pastPaths s (chamberIntegers x) (pastFields R n s ω)) =
      observedProcess (times j) (rawPaths R (chamberNaturals x) ω) := by
    apply observedProcess_congr
    intro u hu i
    have hus : (u : ℝ) ≤ s := by exact_mod_cast hu.trans (hs j)
    change InfiniteFlow.flow R 0 (min (u : ℝ) s) (chamberIntegers x i) (ω i) =
      InfiniteFlow.flow R 0 u (chamberNaturals x i) (ω i)
    rw [congrFun (chamberNaturals_cast hL x) i]
    exact congrArg (fun v : ℝ => InfiniteFlow.flow R 0 v (chamberIntegers x i) (ω i)) (min_eq_left hus)
  rw [he,hω (times j)]


@[simp] theorem liveChamber_chamberLive {R : Rates} (hL : R.lattice = .halfLine) {n : ℕ}
    (x : Chamber R.lattice n) : liveChamber hL (chamberLive hL x) = x := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  rfl

/-- Actual one-time killed-state mass, including the cemetery target. -/
theorem process_endpoint {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n : ℕ}
    (t : ℝ≥0) (x : Chamber R.lattice n) (w : NaturalKilledProcess.State n) :
    NaturalIndependentPaths.law R n {ω | process R (chamberNaturals x) t ω = w} =
      kernel hL t (some (chamberLive hL x)) w := by
  rw [kernel_eq_pathLaw_endpoint hR hL hN,pathLaw,liveChamber_chamberLive,
    NaturalKilledProcess.pathLaw,Measure.map_apply (pathMap_measurable R _)
      (measurableSet_eq_fun (measurable_pi_apply (t : ℝ)) measurable_const)]
  rfl

theorem history_succ_iff {R : Rates} {n : ℕ} (x : Chamber R.lattice n)
    (times : ℕ → ℝ≥0) (a : ℕ → NaturalKilledProcess.State n) (m : ℕ)
    (ω : NaturalIndependentPaths.Sample n) :
    ω ∈ history x times a (m+1) ↔ ω ∈ history x times a m ∧
      process R (chamberNaturals x) (times (m+1)) ω = a (m+1) := by
  change (∀ j : Fin ((m+1)+1), _) ↔ (∀ j : Fin (m+1), _) ∧ _
  exact Fin.forall_fin_succ'

/-- Full-state history factorization at a deterministic cut. -/
theorem history_mass_succ {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n : ℕ} (x : Chamber R.lattice n)
    (times : ℕ → ℝ≥0) (hmono : Monotone times) (a : ℕ → NaturalKilledProcess.State n) (m : ℕ) :
    NaturalIndependentPaths.law R n (history x times a (m+1)) =
      NaturalIndependentPaths.law R n (history x times a m) *
        kernel hL (times (m+1)-times m) (a m) (a (m+1)) := by
  let s := times m
  let t := times (m+1)-times m
  have hst : s+t = times (m+1) := add_tsub_cancel_of_le (hmono (Nat.le_succ m))
  have hb (j : Fin (m+1)) : times j ≤ s := hmono (by have := j.isLt; omega)
  have h := past_event_bridge hR hL hN n s t x (a m) (a (m+1))
    (pastHistory s x times a m) (measurableSet_pastHistory s x times a m)
  have he : ∀ᵐ ω ∂NaturalIndependentPaths.law R n,
      (pastFields R n s ω ∈ pastHistory s x times a m ∧
        process R (chamberNaturals x) s ω = a m) ↔ ω ∈ history x times a m := by
    filter_upwards [ae_history_iff_pastHistory hR hL hN x times a m s hb] with ω hω
    rw [← hω]
    exact ⟨fun hh => hh.1,fun hh => ⟨hh,hh ⟨m,Nat.lt_succ_self m⟩⟩⟩
  have hr : NaturalIndependentPaths.law R n {ω | pastFields R n s ω ∈ pastHistory s x times a m ∧
      process R (chamberNaturals x) s ω = a m} =
      NaturalIndependentPaths.law R n (history x times a m) :=
    measure_congr (he.mono fun _ hω => propext hω)
  have hl : NaturalIndependentPaths.law R n {ω | pastFields R n s ω ∈ pastHistory s x times a m ∧
      process R (chamberNaturals x) s ω = a m ∧ process R (chamberNaturals x) ((s : ℝ)+t) ω = a (m+1)} =
      NaturalIndependentPaths.law R n (history x times a (m+1)) := by
    apply measure_congr
    filter_upwards [he] with ω hω
    apply propext
    rw [history_succ_iff]
    have htime : (s : ℝ)+t = (times (m+1) : ℝ) := by exact_mod_cast hst
    rw [htime]
    exact and_assoc.symm.trans (and_congr_left (fun _ => hω))
  rw [hl,hr] at h
  exact h

/-- Actual full killed finite-dimensional distributions, including every
cemetery pattern. The honest transition kernel was defined explicitly above. -/
theorem history_mass {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n : ℕ} (x : Chamber R.lattice n)
    (times : ℕ → ℝ≥0) (hmono : Monotone times) (a : ℕ → NaturalKilledProcess.State n) (m : ℕ) :
    NaturalIndependentPaths.law R n (history x times a m) =
      kernel hL (times 0) (some (chamberLive hL x)) (a 0) *
        ∏ j ∈ Finset.range m, kernel hL (times (j+1)-times j) (a j) (a (j+1)) := by
  induction m with
  | zero =>
    have he : history x times a 0 = {ω | process R (chamberNaturals x) (times 0) ω = a 0} := by
      ext ω
      change (∀ j : Fin 1, _) ↔ _
      exact Fin.forall_fin_one
    rw [he,process_endpoint hR hL hN (times 0) x (a 0)]
    simp only [Finset.range_zero,Finset.prod_empty,mul_one]
  | succ m ih =>
    rw [history_mass_succ hR hL hN x times hmono a m,ih,Finset.prod_range_succ,mul_assoc]

/-- Standard finite-index FDD for the actual full cemetery-valued process. -/
theorem pathLaw_fdd {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n m : ℕ}
    (x : Chamber R.lattice n) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m+1) → NaturalKilledProcess.State n) :
    NaturalKilledProcess.pathLaw R (chamberNaturals x) {f | ∀ j : Fin (m+1), f (times j) = a j} =
      kernel hL (times 0) (some (chamberLive hL x)) (a 0) *
        ∏ j : Fin m, kernel hL (times j.succ-times j.castSucc) (a j.castSucc) (a j.succ) := by
  let c : ℕ → Fin (m+1) := fun j => ⟨min j m,by omega⟩
  have hc : Monotone c := fun i j hij => by
    change min i m ≤ min j m
    exact min_le_min_right m hij
  let T := times ∘ c
  let b := a ∘ c
  have h := history_mass hR hL hN x T (hmono.comp hc) b m
  have hl : NaturalIndependentPaths.law R n (history x T b m) =
      NaturalKilledProcess.pathLaw R (chamberNaturals x) {f | ∀ j : Fin (m+1), f (times j) = a j} := by
    rw [NaturalKilledProcess.pathLaw,Measure.map_apply (pathMap_measurable R _)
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
  rw [hl] at h
  have h0 : c 0 = 0 := Fin.ext (min_eq_left (Nat.zero_le m))
  have hp : (∏ j ∈ Finset.range m, kernel hL (T (j+1)-T j) (b j) (b (j+1))) =
      ∏ j : Fin m, kernel hL (times j.succ-times j.castSucc) (a j.castSucc) (a j.succ) := by
    rw [← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro j _
    have hj : c j = j.castSucc := Fin.ext (min_eq_left (Nat.le_of_lt j.isLt))
    have hj1 : c (j+1) = j.succ := Fin.ext (min_eq_left (by have := j.isLt; omega))
    simp only [T,b,Function.comp_apply,hj,hj1]
  rw [hp] at h
  simpa only [T,b,Function.comp_apply,h0] using h

/-- The full cemetery-valued FDD on the genuine càdlàg path probability law. -/
theorem cadlagLaw_fdd {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n m : ℕ}
    (x : Chamber R.lattice n) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m+1) → NaturalKilledProcess.State n) :
    cadlagLaw R (chamberNaturals x) {f | ∀ j : Fin (m+1), PathSpace.eval (times j) f = a j} =
      kernel hL (times 0) (some (chamberLive hL x)) (a 0) *
        ∏ j : Fin m, kernel hL (times j.succ-times j.castSucc) (a j.castSucc) (a j.succ) := by
  rw [← pathLaw_fdd hR hL hN x times hmono a,← cadlagLaw_map_coe]
  rw [Measure.map_apply measurable_subtype_coe
    (by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_eq_fun
        (show Measurable (fun f : ℝ → NaturalKilledProcess.State n => f (times j)) from measurable_pi_apply _)
        measurable_const)]
  rfl

/-- Actual two-time probabilities for all current and terminal states. -/
theorem two_time_mass {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n : ℕ}
    (s t : ℝ≥0) (x : Chamber R.lattice n) (z w : NaturalKilledProcess.State n) :
    NaturalIndependentPaths.law R n {ω | process R (chamberNaturals x) s ω = z ∧
      process R (chamberNaturals x) ((s : ℝ)+t) ω = w} =
      kernel hL s (some (chamberLive hL x)) z * kernel hL t z w := by
  simpa only [Set.mem_univ,true_and,process_endpoint hR hL hN s x z] using
    past_event_bridge hR hL hN n s t x z w Set.univ MeasurableSet.univ

/-- Honest-kernel Chapman--Kolmogorov from the actual full-state two-time
law and its countable partition at the deterministic cut. -/
theorem kernel_comp {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n : ℕ}
    (s t : ℝ≥0) (z w : NaturalKilledProcess.State n) :
    (∑' v : NaturalKilledProcess.State n, kernel hL s z v * kernel hL t v w) = kernel hL (s+t) z w := by
  cases z with
  | none =>
    have he : (fun v : NaturalKilledProcess.State n => kernel hL s none v * kernel hL t v w) =
        (fun v => if v = none then kernel hL t none w else 0) := by
      funext v
      cases v <;> simp [kernel]
    rw [he]
    simp only [tsum_ite_eq]
    cases w <;> rfl
  | some z =>
    let x := liveChamber hL z
    let A := fun v : NaturalKilledProcess.State n => {ω : NaturalIndependentPaths.Sample n |
      process R (chamberNaturals x) s ω = v ∧ process R (chamberNaturals x) ((s : ℝ)+t) ω = w}
    have hm (v : NaturalKilledProcess.State n) : MeasurableSet (A v) :=
      (measurableSet_eq_fun (process_measurable R _ s) measurable_const).inter
        (measurableSet_eq_fun (process_measurable R _ ((s : ℝ)+t)) measurable_const)
    have hd : Pairwise (fun u v : NaturalKilledProcess.State n => Disjoint (A u) (A v)) := by
      intro u v huv
      apply Set.disjoint_left.mpr
      intro ω hu hv
      exact huv (hu.1.symm.trans hv.1)
    have hu : (⋃ v, A v) = {ω : NaturalIndependentPaths.Sample n |
        process R (chamberNaturals x) ((s : ℝ)+t) ω = w} := by
      ext ω
      constructor
      · intro h
        obtain ⟨v,hv⟩ := Set.mem_iUnion.mp h
        exact hv.2
      · intro h
        exact Set.mem_iUnion.mpr ⟨process R (chamberNaturals x) s ω,rfl,h⟩
    calc
      _ = ∑' v : NaturalKilledProcess.State n, NaturalIndependentPaths.law R n (A v) := by
        apply tsum_congr
        intro v
        simpa only [x,chamberLive_liveChamber] using (two_time_mass hR hL hN s t x v w).symm
      _ = _ := by
        rw [← measure_iUnion hd hm,hu]
        simpa only [NNReal.coe_add,x,chamberLive_liveChamber] using
          process_endpoint hR hL hN (s+t) x w


/-- The absorbing cemetery row telescopes in every finite history. -/
theorem none_history_weight {R : Rates} (hL : R.lattice = .halfLine) {n : ℕ}
    (times : ℕ → ℝ≥0) (a : ℕ → NaturalKilledProcess.State n) (m : ℕ) :
    kernel hL (times 0) none (a 0) *
      (∏ j ∈ Finset.range m, kernel hL (times (j+1)-times j) (a j) (a (j+1))) =
      if ∀ j : Fin (m+1), a j = none then 1 else 0 := by
  induction m with
  | zero =>
    simp only [Finset.range_zero,Finset.prod_empty,mul_one]
    have he : (∀ j : Fin (0+1), a j = none) ↔ a 0 = none := Fin.forall_fin_one
    simp only [he]
    cases a 0 <;> simp [kernel]
  | succ m ih =>
    rw [Finset.prod_range_succ,← mul_assoc,ih]
    by_cases hp : ∀ j : Fin (m+1), a j = none
    · have hm := hp ⟨m,Nat.lt_succ_self m⟩
      have he : (∀ j : Fin ((m+1)+1), a j = none) ↔ a (m+1) = none := by
        rw [Fin.forall_fin_succ']
        exact ⟨fun hh => hh.2,fun hh => ⟨fun j => hp j,hh⟩⟩
      simp only [he]
      simp only [hp,hm]
      cases a (m+1) <;> simp [kernel]
    · have hn : ¬ ∀ j : Fin ((m+1)+1), a j = none := fun hh => hp (fun j => hh j.castSucc)
      simp only [hp,hn,ite_false,zero_mul]

/-- Uniform FDD for the actual path law from every initial state, including
an initially absorbed cemetery state. -/
theorem pathLaw_fdd_all {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n m : ℕ}
    (z : NaturalKilledProcess.State n) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m+1) → NaturalKilledProcess.State n) :
    pathLaw hL z {f | ∀ j : Fin (m+1), f (times j) = a j} =
      kernel hL (times 0) z (a 0) *
        ∏ j : Fin m, kernel hL (times j.succ-times j.castSucc) (a j.castSucc) (a j.succ) := by
  cases z with
  | some z =>
    simpa only [pathLaw,chamberLive_liveChamber] using
      pathLaw_fdd hR hL hN (liveChamber hL z) times hmono a
  | none =>
    let c : ℕ → Fin (m+1) := fun j => ⟨min j m,by omega⟩
    let T := times ∘ c
    let b := a ∘ c
    have h := none_history_weight hL T b m
    have h0 : c 0 = 0 := Fin.ext (min_eq_left (Nat.zero_le m))
    have hp : (∏ j ∈ Finset.range m, kernel hL (T (j+1)-T j) (b j) (b (j+1))) =
        ∏ j : Fin m, kernel hL (times j.succ-times j.castSucc) (a j.castSucc) (a j.succ) := by
      rw [← Fin.prod_univ_eq_prod_range]
      apply Finset.prod_congr rfl
      intro j _
      have hj : c j = j.castSucc := Fin.ext (min_eq_left (Nat.le_of_lt j.isLt))
      have hj1 : c (j+1) = j.succ := Fin.ext (min_eq_left (by have := j.isLt; omega))
      simp only [T,b,Function.comp_apply,hj,hj1]
    rw [hp] at h
    have hall : (∀ j : Fin (m+1), b j = none) ↔ ∀ j : Fin (m+1), a j = none := by
      apply forall_congr'
      intro j
      have hj : c j = j := Fin.ext (min_eq_left (by have := j.isLt; omega))
      simp only [b,Function.comp_apply,hj]
    simp only [hall] at h
    have hw : kernel hL (times 0) none (a 0) *
        (∏ j : Fin m, kernel hL (times j.succ-times j.castSucc) (a j.castSucc) (a j.succ)) =
        if ∀ j : Fin (m+1), a j = none then 1 else 0 := by
      simpa only [T,b,Function.comp_apply,h0] using h
    rw [hw,pathLaw,Measure.dirac_apply' _
      (by
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun j => measurableSet_eq_fun
          (show Measurable (fun f : ℝ → NaturalKilledProcess.State n => f (times j)) from measurable_pi_apply _)
          measurable_const)]
    by_cases ha : ∀ j : Fin (m+1), a j = none
    · have hh : (fun _ : ℝ => (none : NaturalKilledProcess.State n)) ∈
          {f : ℝ → NaturalKilledProcess.State n | ∀ j : Fin (m+1), f (times j) = a j} :=
        fun j => (ha j).symm
      rw [ite_eq_left ha,Set.indicator_of_mem hh]
      rfl
    · have hh : (fun _ : ℝ => (none : NaturalKilledProcess.State n)) ∉
          {f : ℝ → NaturalKilledProcess.State n | ∀ j : Fin (m+1), f (times j) = a j} :=
        fun h => ha (fun j => (h j).symm)
      rw [ite_eq_right ha,Set.indicator_of_notMem hh]

/-- The zero-time kernel is the actual initial Dirac law. -/
theorem kernel_zero {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n : ℕ}
    (z w : NaturalKilledProcess.State n) : kernel hL 0 z w = if w = z then 1 else 0 := by
  cases z with
  | none => cases w <;> simp [kernel]
  | some z =>
    rw [kernel_eq_pathLaw_endpoint hR hL hN,pathLaw,NaturalKilledProcess.pathLaw,
      Measure.map_apply (pathMap_measurable R _)
        (measurableSet_eq_fun (measurable_pi_apply ((0 : ℝ≥0) : ℝ)) measurable_const)]
    have he : (NaturalKilledProcess.pathMap R (chamberNaturals (liveChamber hL z))) ⁻¹'
        {f | f ((0 : ℝ≥0) : ℝ) = w} =
        if w = some z then Set.univ else ∅ := by
      ext ω
      have hi := process_initial_chamber hL (liveChamber hL z) ω
      rw [chamberLive_liveChamber] at hi
      by_cases hw : w = some z
      · subst w
        simp only [NaturalKilledProcess.pathMap,Set.mem_preimage,Set.mem_ofPred_eq,NNReal.coe_zero,hi,
          ite_true,Set.mem_univ]
      · have hn : some z ≠ w := Ne.symm hw
        simp only [NaturalKilledProcess.pathMap,Set.mem_preimage,Set.mem_ofPred_eq,NNReal.coe_zero,hi,hn,hw,
          ite_false,Set.mem_empty_iff_false]
    rw [he]
    split_ifs <;> simp only [measure_univ,measure_empty]

/-- Genuine càdlàg path laws from every state, including a constant cemetery
path for an initially absorbed state. -/
def cadlagPathLaw {R : Rates} (hL : R.lattice = .halfLine) {n : ℕ}
    (z : NaturalKilledProcess.State n) : Measure (PathSpace.Space (NaturalKilledProcess.State n)) :=
  match z with
  | none => Measure.dirac ⟨fun _ => none,IsCadlag.const⟩
  | some z => NaturalKilledProcess.cadlagLaw R (chamberNaturals (liveChamber hL z))

instance cadlagPathLaw_probability {R : Rates} (hL : R.lattice = .halfLine) {n : ℕ}
    (z : NaturalKilledProcess.State n) : IsProbabilityMeasure (cadlagPathLaw hL z) := by
  cases z <;> simp only [cadlagPathLaw] <;> infer_instance

theorem cadlagPathLaw_map_coe {R : Rates} (hL : R.lattice = .halfLine) {n : ℕ}
    (z : NaturalKilledProcess.State n) : (cadlagPathLaw hL z).map Subtype.val = pathLaw hL z := by
  cases z with
  | none => rw [cadlagPathLaw,pathLaw,Measure.map_dirac' measurable_subtype_coe]
  | some z => exact cadlagLaw_map_coe R _

/-- Every full honest-kernel FDD is realized by the actual càdlàg process law. -/
theorem cadlagPathLaw_fdd {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n m : ℕ}
    (z : NaturalKilledProcess.State n) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (m+1) → NaturalKilledProcess.State n) :
    cadlagPathLaw hL z {f | ∀ j : Fin (m+1), PathSpace.eval (times j) f = a j} =
      kernel hL (times 0) z (a 0) *
        ∏ j : Fin m, kernel hL (times j.succ-times j.castSucc) (a j.castSucc) (a j.succ) := by
  rw [← pathLaw_fdd_all hR hL hN z times hmono a,← cadlagPathLaw_map_coe]
  rw [Measure.map_apply measurable_subtype_coe
    (by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_eq_fun
        (show Measurable (fun f : ℝ → NaturalKilledProcess.State n => f (times j)) from measurable_pi_apply _)
        measurable_const)]
  rfl

/-- Complete observable killed history on the closed nonnegative past. -/
abbrev KilledPastTime (s : ℝ≥0) := {u : ℝ≥0 // u ≤ s}
abbrev KilledPastSpace (n : ℕ) (s : ℝ≥0) := KilledPastTime s → NaturalKilledProcess.State n

def killedPastMap (R : Rates) {n : ℕ} (a : Fin n → ℕ) (s : ℝ≥0)
    (ω : NaturalIndependentPaths.Sample n) : KilledPastSpace n s := fun u => process R a u.val ω

theorem killedPastMap_measurable (R : Rates) {n : ℕ} (a : Fin n → ℕ) (s : ℝ≥0) :
    Measurable (killedPastMap R a s) := Measurable.of_eval fun u => process_measurable R a u.val

def observedPastMap {R : Rates} {n : ℕ} (s : ℝ≥0) (x : Chamber R.lattice n)
    (P : PastSpace n s) : KilledPastSpace n s :=
  fun u => observedProcess u.val (pastPaths s (chamberIntegers x) P)

theorem observedPastMap_measurable {R : Rates} {n : ℕ} (s : ℝ≥0) (x : Chamber R.lattice n) :
    Measurable (observedPastMap s x) := Measurable.of_eval fun u =>
  (observedProcess_measurable u.val).comp (pastPaths_measurable s _)

/-- The entire actual killed history has a measurable full-past version.
This equality is simultaneous in every past time and is asserted only a.s. -/
theorem ae_killedPastMap_eq {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {n : ℕ}
    (s : ℝ≥0) (x : Chamber R.lattice n) :
    killedPastMap R (chamberNaturals x) s =ᵐ[NaturalIndependentPaths.law R n]
      (fun ω => observedPastMap s x (pastFields R n s ω)) := by
  filter_upwards [ae_observedProcess_eq hR hL hN (chamberNaturals x)] with ω hω
  funext u
  rw [killedPastMap,observedPastMap,← hω u.val]
  apply observedProcess_congr
  intro v hv i
  have hvs : (v : ℝ) ≤ s := by exact_mod_cast hv.trans u.property
  change InfiniteFlow.flow R 0 v (chamberNaturals x i) (ω i) =
    InfiniteFlow.flow R 0 (min (v : ℝ) s) (chamberIntegers x i) (ω i)
  rw [congrFun (chamberNaturals_cast hL x) i]
  exact (congrArg (fun r : ℝ => InfiniteFlow.flow R 0 r (chamberIntegers x i) (ω i)) (min_eq_left hvs)).symm

/-- Deterministic-time Markov property against every measurable event of the
complete actual killed history, with arbitrary live or cemetery targets. -/
theorem killed_past_event_bridge {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (n : ℕ) (s t : ℝ≥0) (x : Chamber R.lattice n) (z w : NaturalKilledProcess.State n)
    (A : Set (KilledPastSpace n s)) (hA : MeasurableSet A) :
    NaturalIndependentPaths.law R n {ω | killedPastMap R (chamberNaturals x) s ω ∈ A ∧
      process R (chamberNaturals x) s ω = z ∧ process R (chamberNaturals x) ((s : ℝ)+t) ω = w} =
    NaturalIndependentPaths.law R n {ω | killedPastMap R (chamberNaturals x) s ω ∈ A ∧
      process R (chamberNaturals x) s ω = z} * kernel hL t z w := by
  have h := past_event_bridge hR hL hN n s t x z w ((observedPastMap s x) ⁻¹' A)
    ((observedPastMap_measurable s x) hA)
  have he := ae_killedPastMap_eq hR hL hN s x
  have hl : NaturalIndependentPaths.law R n {ω | pastFields R n s ω ∈ (observedPastMap s x) ⁻¹' A ∧
      process R (chamberNaturals x) s ω = z ∧ process R (chamberNaturals x) ((s : ℝ)+t) ω = w} =
      NaturalIndependentPaths.law R n {ω | killedPastMap R (chamberNaturals x) s ω ∈ A ∧
        process R (chamberNaturals x) s ω = z ∧ process R (chamberNaturals x) ((s : ℝ)+t) ω = w} := by
    apply measure_congr
    filter_upwards [he] with ω hω
    exact propext (and_congr_left (fun _ => by rw [hω]; rfl))
  have hr : NaturalIndependentPaths.law R n {ω | pastFields R n s ω ∈ (observedPastMap s x) ⁻¹' A ∧
      process R (chamberNaturals x) s ω = z} =
      NaturalIndependentPaths.law R n {ω | killedPastMap R (chamberNaturals x) s ω ∈ A ∧
        process R (chamberNaturals x) s ω = z} := by
    apply measure_congr
    filter_upwards [he] with ω hω
    exact propext (and_congr_left (fun _ => by rw [hω]; rfl))
  rw [hl,hr] at h
  exact h

#print axioms killed_past_event_bridge
#print axioms kernel_eq_pathLaw_endpoint
#print axioms kernel_tsum
#print axioms past_event_bridge
#print axioms ae_history_iff_pastHistory
#print axioms pathLaw_fdd
#print axioms cadlagLaw_fdd
#print axioms kernel_comp
#print axioms pathLaw_fdd_all
#print axioms kernel_zero
#print axioms cadlagPathLaw_fdd
end KM.Graphical.NaturalKilledCemeteryMarkov
