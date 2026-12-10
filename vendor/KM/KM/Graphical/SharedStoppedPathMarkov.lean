module

public import KM.Graphical.SharedStoppedPath
public import KM.Graphical.AdmissibleKilledCemeteryMarkov

/-! The whole past of the actual stopped shared row factors from its
shifted future at a deterministic cut. Combined with the common endpoint
law this gives the Markov kernel of the independently driven killed row. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace KM.Graphical.SharedStoppedPath
open AdmissibleKilledProcess (chamberLive liveChamber chamberLive_liveChamber pack pack_eq_some_iff)
open AdmissibleKilledMarkov (past KilledPastSpace past_measurable)
open AdmissibleKilledCemeteryMarkov (kernel_none)
open UnboundedKilledPaths (chamberIntegers)
open InfiniteFlow FlowShift FullPastFlowFactorization NaturalNonnegativeFlow

/-- The whole stopped history is a measurable function of the one earlier
clock field, including every real time of the nonnegative observation interval. -/
def pastFromField (R : Rates) {n : ℕ} (s : ℝ≥0) (x : Chamber R.lattice n)
    (P : FullPastSpace s) : KilledPastSpace R n s :=
  fun u => pack R (fun i => P ⟨0,s.2⟩ ⟨u.val,u.property⟩ (chamberIntegers x i))

theorem pastFromField_measurable (R : Rates) {n : ℕ} (s : ℝ≥0) (x : Chamber R.lattice n) :
    Measurable (pastFromField R s x) := by
  apply Measurable.of_eval
  intro u
  apply (measurable_of_countable (pack R)).comp
  exact Measurable.of_eval fun i => (measurable_pi_apply (chamberIntegers x i)).comp
    ((measurable_pi_apply (⟨u.val,u.property⟩ : FullPastTime s)).comp (measurable_pi_apply _))

theorem ae_pastFromField (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (s : ℝ≥0) (x : Chamber R.lattice n) :
    ∀ᵐ ω ∂law (activeRates R dual),
      past R s (killedMap R dual x ω) =
        pastFromField R s x (fullPastFlowMap (activeRates R dual) s ω) := by
  filter_upwards [ae_killedMap_eval R hA dual x] with ω hω
  funext u
  exact hω u.val u.val.2

abbrev FutureField := ℝ≥0 → ℝ≥0 → ℤ → ℤ

/-- Packed endpoint from a fixed live start in a future field. Permanent
coalescence and absorption make endpoint liveness equivalent to survival. -/
def futureFromField (R : Rates) {n : ℕ} (t : ℝ≥0) (z : Chamber R.lattice n)
    (F : FutureField) : AdmissibleKilledProcess.State R n :=
  pack R (fun i => F 0 t (chamberIntegers z i))

theorem futureFromField_measurable (R : Rates) {n : ℕ} (t : ℝ≥0) (z : Chamber R.lattice n) :
    Measurable (futureFromField R t z) := by
  apply (measurable_of_countable (pack R)).comp
  exact Measurable.of_eval fun i => (measurable_pi_apply (chamberIntegers z i)).comp
    ((measurable_pi_apply t).comp (measurable_pi_apply (0 : ℝ≥0)))

theorem ae_cut (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (s t : ℝ≥0) (x z : Chamber R.lattice n) :
    ∀ᵐ ω ∂law (activeRates R dual),
      PathSpace.eval s (killedMap R dual x ω) = some (chamberLive z) →
        PathSpace.eval ((s : ℝ)+t) (killedMap R dual x ω) =
          futureFromField R t z (shiftedPositiveFlowMap (activeRates R dual) s ω) := by
  filter_upwards [ae_killedMap_eval R hA dual x,
    AdmissibleCoalescingLaw.ae_active_nonnegativeGood R hA dual] with ω hω hg hz
  rw [hω s s.2, pack_eq_some_iff] at hz
  refine (hω ((s : ℝ)+(t : ℝ)) (add_nonneg s.2 t.2)).trans ?_
  congr 1
  funext i
  change flow (activeRates R dual) 0 ((s : ℝ)+t) (chamberIntegers x i) ω =
    flow (activeRates R dual) ((s : ℝ)+((0 : ℝ≥0) : ℝ)) ((s : ℝ)+t) (chamberIntegers z i) ω
  rw [NNReal.coe_zero, add_zero]
  calc
    _ = flow (activeRates R dual) s ((s : ℝ)+t) (rawRow R dual x ω s i) ω :=
      flow_comp hg le_rfl s.2 (le_add_of_nonneg_right t.2) (chamberIntegers x i)
    _ = _ := congrArg (fun a => flow (activeRates R dual) s ((s : ℝ)+t) a ω) (congrFun hz i)

theorem future_mass (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (s t : ℝ≥0) (z : Chamber R.lattice n) (w : AdmissibleKilledProcess.State R n) :
    law (activeRates R dual)
      {ω | futureFromField R t z (shiftedPositiveFlowMap (activeRates R dual) s ω) = w} =
      AdmissibleKilledCemeteryMarkov.kernel R dual t (some (chamberLive z)) w := by
  let A := activeRates R dual
  let U : Set FutureField := {F | futureFromField R t z F = w}
  have hU : MeasurableSet U :=
    measurableSet_eq_fun (futureFromField_measurable R t z) measurable_const
  have he := congrArg (fun μ : Measure FutureField => μ U)
    (NaturalFlowStationarity.positiveFlowMap_stationary A s.2)
  change law A ((shiftedPositiveFlowMap A s) ⁻¹' U) = _
  have hm : MeasurableSet {f : PathSpace.Space (AdmissibleKilledProcess.State R n) | PathSpace.eval t f = w} :=
    measurableSet_eq_fun (PathSpace.measurable_eval t) measurable_const
  calc
    _ = ((law A).map (shiftedPositiveFlowMap A s)) U :=
      (Measure.map_apply (shiftedPositiveFlowMap_measurable A s) hU).symm
    _ = ((law A).map (positiveFlowMap A)) U := he
    _ = law A ((positiveFlowMap A) ⁻¹' U) :=
      Measure.map_apply (positiveFlowMap_measurable A) hU
    _ = cadlagLaw R dual z {f | PathSpace.eval t f = w} := by
      rw [cadlagLaw, Measure.map_apply (killedMap_measurable R dual z) hm]
      apply measure_congr
      filter_upwards [ae_killedMap_eval R hA dual z] with ω hω
      change (futureFromField R t z (positiveFlowMap A ω) = w) =
        (PathSpace.eval t (killedMap R dual z ω) = w)
      rw [hω t t.2]
      simp only [futureFromField, positiveFlowMap, NNReal.coe_zero, A]
      rfl
    _ = AdmissibleKilledCemeteryMarkov.kernel R dual t (some (chamberLive z)) w := by
      rw [endpoint_eq_independent R hA dual z t t.2 w]
      simp only [AdmissibleKilledCemeteryMarkov.kernel, AdmissibleKilledCemeteryMarkov.pathLaw, AdmissibleKilledProcess.liveChamber_chamberLive]

/-- Markov factorization against any measurable whole stopped past event
at a live cut. The prefix and continuation read the same shared clock. -/
theorem past_live_bridge (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (s t : ℝ≥0) (x z : Chamber R.lattice n) (w : AdmissibleKilledProcess.State R n)
    (C : Set (KilledPastSpace R n s)) (hC : MeasurableSet C) :
    cadlagLaw R dual x {f | past R s f ∈ C ∧ PathSpace.eval s f = some (chamberLive z) ∧
      PathSpace.eval ((s : ℝ)+t) f = w} =
      cadlagLaw R dual x {f | past R s f ∈ C ∧ PathSpace.eval s f = some (chamberLive z)} *
        AdmissibleKilledCemeteryMarkov.kernel R dual t (some (chamberLive z)) w := by
  let A := activeRates R dual
  let P : Set (FullPastSpace s) := {p | pastFromField R s x p ∈ C ∧
    pastFromField R s x p ⟨s, le_rfl⟩ = some (chamberLive z)}
  let F : Set FutureField := {f | futureFromField R t z f = w}
  have hP : MeasurableSet P := ((pastFromField_measurable R s x) hC).inter
    (measurableSet_eq_fun ((measurable_pi_apply _).comp (pastFromField_measurable R s x))
      measurable_const)
  have hF : MeasurableSet F :=
    measurableSet_eq_fun (futureFromField_measurable R t z) measurable_const
  have hpast := ae_pastFromField R hA dual s x
  have hcut := ae_cut R hA dual s t x z
  have hleft : MeasurableSet {f : PathSpace.Space (AdmissibleKilledProcess.State R n) |
      past R s f ∈ C ∧ PathSpace.eval s f = some (chamberLive z) ∧
        PathSpace.eval ((s : ℝ)+t) f = w} :=
    ((past_measurable R s) hC).inter
      ((measurableSet_eq_fun (PathSpace.measurable_eval s) measurable_const).inter
        (measurableSet_eq_fun (PathSpace.measurable_eval ((s : ℝ)+t)) measurable_const))
  have hright : MeasurableSet {f : PathSpace.Space (AdmissibleKilledProcess.State R n) |
      past R s f ∈ C ∧ PathSpace.eval s f = some (chamberLive z)} :=
    ((past_measurable R s) hC).inter (measurableSet_eq_fun (PathSpace.measurable_eval s) measurable_const)
  rw [cadlagLaw, Measure.map_apply (killedMap_measurable R dual x) hleft,
    Measure.map_apply (killedMap_measurable R dual x) hright]
  calc
    _ = law A ((fullPastFlowMap A s) ⁻¹' P ∩ (shiftedPositiveFlowMap A s) ⁻¹' F) := by
      apply measure_congr
      filter_upwards [hpast, hcut] with ω hω hc
      apply propext
      change (_ ∧ (_ ∧ _)) ↔ ((pastFromField R s x _ ∈ C ∧
        pastFromField R s x _ ⟨s,le_rfl⟩ = _) ∧ _)
      rw [← hω]
      change (_ ∧ (PathSpace.eval s (killedMap R dual x ω) = _ ∧ _)) ↔
        ((_ ∧ PathSpace.eval s (killedMap R dual x ω) = _) ∧ _)
      rw [and_assoc]
      apply and_congr_right
      intro _
      exact and_congr_right (fun hz => by rw [hc hz]; rfl)
    _ = law A ((fullPastFlowMap A s) ⁻¹' P) * law A ((shiftedPositiveFlowMap A s) ⁻¹' F) :=
      (NaturalClockFactorization.fullPastFlow_indep_futureFlow A s).measure_inter_preimage_eq_mul
        P F hP hF
    _ = _ := by
      rw [show law A ((shiftedPositiveFlowMap A s) ⁻¹' F) =
        AdmissibleKilledCemeteryMarkov.kernel R dual t (some (chamberLive z)) w from future_mass R hA dual s t z w]
      congr 1
      apply measure_congr
      filter_upwards [hpast] with ω hω
      apply propext
      change (pastFromField R s x _ ∈ C ∧ pastFromField R s x _ ⟨s,le_rfl⟩ = _) ↔ _
      rw [← hω]
      rfl

/-- The whole stopped shared history has the same transition kernel as the
independently driven killed row, including transitions to the cemetery. -/
theorem past_bridge (R : Rates) (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (s t : ℝ≥0) (x : Chamber R.lattice n) (z w : AdmissibleKilledProcess.State R n)
    (C : Set (KilledPastSpace R n s)) (hC : MeasurableSet C) :
    cadlagLaw R dual x {f | past R s f ∈ C ∧ PathSpace.eval s f = z ∧
      PathSpace.eval ((s : ℝ)+t) f = w} =
      cadlagLaw R dual x {f | past R s f ∈ C ∧ PathSpace.eval s f = z} * AdmissibleKilledCemeteryMarkov.kernel R dual t z w := by
  cases z with
  | some z =>
    simpa only [chamberLive_liveChamber] using past_live_bridge R hA dual s t x (liveChamber z) w C hC
  | none =>
    have he : {f : PathSpace.Space (AdmissibleKilledProcess.State R n) |
        past R s f ∈ C ∧ PathSpace.eval s f = none ∧ PathSpace.eval ((s : ℝ)+t) f = w}
        =ᵐ[cadlagLaw R dual x] {f | (past R s f ∈ C ∧ PathSpace.eval s f = none) ∧ w = none} := by
      filter_upwards [ae_absorbing R dual x s ((s : ℝ)+t) (le_add_of_nonneg_right t.2)] with f hf
      apply propext
      rw [and_assoc]
      apply and_congr_right
      intro _
      exact and_congr_right (fun h => by rw [hf h]; exact eq_comm)
    rw [measure_congr he, kernel_none]
    by_cases hw : w = none <;> simp [hw]

#print axioms past_bridge

end KM.Graphical.SharedStoppedPath
