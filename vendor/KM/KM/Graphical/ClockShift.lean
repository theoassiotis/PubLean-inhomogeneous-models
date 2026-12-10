module

public import KM.Graphical.ClockIncrements
public import DetStructures.Path.PoissonClock.FDD.Ordered
public import Mathlib.Data.Finset.Sort
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Probability.Independence.Process.Basic

/-! Whole future count-path stationarity for the actual exponential product
clock. This concerns the renewal clock, not an assumed graphical Markov law. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators NNReal
namespace KM.Graphical.ClockShift
open DetStructures.Path.Clock ClockIncrements

/-- The actual future count path viewed from deterministic time s. -/
def futureCount (s : ℝ) (t : ℝ≥0) (ω : Space) : ℕ :=
  count (s + t) ω - count s ω

theorem futureCount_measurable (s : ℝ) (t : ℝ≥0) : Measurable (futureCount s t) :=
  (measurable_count _).sub (measurable_count _)

/-- Future counts at cumulative interval lengths are exactly cumulative
sums of the actual interval increments, almost surely. -/
theorem future_count_cumulative {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    {m : ℕ} (δ : Fin m → ℝ) (hδ : ∀ i, 0 ≤ δ i) :
    (fun ω i => count (s + cumulative δ i) ω - count s ω) =ᵐ[clockMeasure c]
      (fun ω i => cumulative (fun j => increment s δ j ω) i) := by
  filter_upwards [ae_goodClock hc] with ω hω
  funext i
  have hi := (increments_eq_iff hs hδ (fun j => increment s δ j ω) hω).mp (fun _ => rfl) i
  omega

/-- Actual finite-dimensional future count laws are stationary at all
ordered nonnegative observation times. -/
theorem finite_future_stationary {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    {m : ℕ} (t : Fin m → ℝ≥0) (ht : Monotone t) :
    (clockMeasure c).map (fun ω i => futureCount s (t i) ω) =
      (clockMeasure c).map (fun ω i => count (t i : ℝ) ω) := by
  let δ := intervalLength t
  have hδ : ∀ i, 0 ≤ δ i := intervalLength_nonneg t ht
  have he := congrArg (fun μ : Measure (Fin m → ℕ) => μ.map (fun d i => cumulative d i))
    (increment_stationary hc hs (show (0 : ℝ) ≤ 0 by rfl) δ hδ)
  have hcum : Measurable (fun d : Fin m → ℕ => fun i => cumulative d i) := by
    unfold cumulative
    fun_prop
  rw [Measure.map_map hcum (measurable_pi_iff.mpr fun i => increment_measurable s δ i),
    Measure.map_map hcum (measurable_pi_iff.mpr fun i => increment_measurable 0 δ i)] at he
  have hleft := future_count_cumulative hc hs δ hδ
  have hright := future_count_cumulative hc (show (0 : ℝ) ≤ 0 by rfl) δ hδ
  have hzero : (fun ω i => count (0 + cumulative δ i) ω - count 0 ω) =ᵐ[clockMeasure c]
      (fun ω i => count (t i : ℝ) ω) := by
    filter_upwards [ae_goodClock hc] with ω hω
    funext i
    simp only [zero_add,count_zero hω,Nat.sub_zero,δ,cumulative_intervalLength]
  calc
    _ = (clockMeasure c).map (fun ω i => cumulative (fun j => increment s δ j ω) i) := by
      apply Measure.map_congr
      simpa only [futureCount,δ,cumulative_intervalLength] using hleft
    _ = (clockMeasure c).map (fun ω i => cumulative (fun j => increment 0 δ j ω) i) := he
    _ = (clockMeasure c).map (fun ω i => count (t i : ℝ) ω) :=
      Measure.map_congr (hright.symm.trans hzero)

/-- Stationarity for any finite set of future observation times, with
its original indexing retained rather than assuming an ordered input. -/
theorem finite_set_future_stationary {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (I : Finset ℝ≥0) :
    (clockMeasure c).map (fun ω => I.restrict (fun t => futureCount s t ω)) =
      (clockMeasure c).map (fun ω => I.restrict (fun t => count (t : ℝ) ω)) := by
  let e := I.orderIsoOfFin rfl
  let t : Fin I.card → ℝ≥0 := fun i => e i
  have ht : Monotone t := fun i j hij => e.monotone hij
  have he := congrArg (fun μ : Measure (Fin I.card → ℕ) =>
    μ.map (fun d (i : I) => d (e.symm i))) (finite_future_stationary hc hs t ht)
  have hm : Measurable (fun d : Fin I.card → ℕ => fun i : I => d (e.symm i)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  rw [Measure.map_map hm (measurable_pi_iff.mpr fun i => futureCount_measurable s (t i)),
    Measure.map_map hm (measurable_pi_iff.mpr fun i => measurable_count (t i))] at he
  simpa only [Function.comp_def,t,OrderIso.apply_symm_apply,Finset.restrict_def] using he

/-- The complete future count trace with the evaluation sigma algebra. -/
def futurePath (s : ℝ) : Space → (ℝ≥0 → ℕ) := fun ω t => futureCount s t ω

/-- The complete count trace of the original exponential product clock. -/
def countPath : Space → (ℝ≥0 → ℕ) := fun ω t => count (t : ℝ) ω

theorem futurePath_measurable (s : ℝ) : Measurable (futurePath s) :=
  Measurable.of_eval fun t => futureCount_measurable s t

theorem countPath_measurable : Measurable countPath :=
  Measurable.of_eval fun t => measurable_count (t : ℝ)

/-- Whole future-path stationarity as an equality of actual probability
measures on all nonnegative real observation times. -/
theorem futurePath_stationary {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    (clockMeasure c).map (futurePath s) = (clockMeasure c).map countPath := by
  let := clockMeasure_probability hc
  apply (map_eq_iff_forall_finset_map_restrict_eq
    (futurePath_measurable s).aemeasurable countPath_measurable.aemeasurable).mpr
  exact finite_set_future_stationary hc hs

/-- The law of the whole future count trace does not depend on its
nonnegative deterministic initial time. -/
theorem futurePath_stationary_between {c s u : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    (clockMeasure c).map (futurePath s) = (clockMeasure c).map (futurePath u) := by
  rw [futurePath_stationary hc hs,futurePath_stationary hc hu]

private theorem first_indep_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} {f : Fin (m+1) → Ω → ℕ} (hm : ∀ i, Measurable (f i))
    (hi : iIndepFun f μ) : IndepFun (f 0) (fun (ω : Ω) (i : Fin m) => f i.succ ω) μ := by
  let S : Finset (Fin (m+1)) := {0}
  let T : Finset (Fin (m+1)) := Finset.univ.erase 0
  have hd : Disjoint S T := by simp [S,T]
  have hh := hi.indepFun_finset S T hd hm
  let L : (S → ℕ) → ℕ := fun d => d ⟨0,by simp [S]⟩
  let U : (T → ℕ) → (Fin m → ℕ) := fun d i => d ⟨i.succ,by simp [T]⟩
  have hL : Measurable L := measurable_pi_apply _
  have hU : Measurable U := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  exact hh.comp hL hU

/-- The accumulated count is independent of the complete finite vector
of subsequent increments, not merely of each increment separately. -/
theorem initial_indep_increment_vector {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    {m : ℕ} (δ : Fin m → ℝ) (hδ : ∀ i, 0 ≤ δ i) :
    IndepFun (count s) (fun ω i => increment s δ i ω) (clockMeasure c) := by
  have hi := initial_and_future_independent hc hs δ hδ
  have hm : ∀ i : Fin (m+1), Measurable
      ((Fin.cons (count s) (increment s δ) : Fin (m+1) → Space → ℕ) i) := by
    intro i
    cases i using Fin.cases
    · exact measurable_count s
    · exact increment_measurable s δ _
  simpa only [Fin.cons_zero,Fin.cons_succ] using first_indep_tail hm hi

/-- Initial count and an ordered finite vector of future count observations
are independent under the actual clock measure. -/
theorem initial_indep_finite_future {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    {m : ℕ} (t : Fin m → ℝ≥0) (ht : Monotone t) :
    IndepFun (count s) (fun ω i => futureCount s (t i) ω) (clockMeasure c) := by
  let δ := intervalLength t
  have hδ : ∀ i, 0 ≤ δ i := intervalLength_nonneg t ht
  have hcum : Measurable (fun d : Fin m → ℕ => fun i => cumulative d i) := by
    unfold cumulative
    fun_prop
  have hi := (initial_indep_increment_vector hc hs δ hδ).comp measurable_id hcum
  apply hi.congr Filter.EventuallyEq.rfl
  simpa only [Function.comp_def,futureCount,δ,cumulative_intervalLength] using
    (future_count_cumulative hc hs δ hδ).symm

/-- The past accumulated count is independent of any finite collection
of future count observations with arbitrary indexing. -/
theorem initial_indep_finite_set_future {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (I : Finset ℝ≥0) :
    IndepFun (count s) (fun ω => I.restrict (fun t => futureCount s t ω)) (clockMeasure c) := by
  let e := I.orderIsoOfFin rfl
  let t : Fin I.card → ℝ≥0 := fun i => e i
  have ht : Monotone t := fun i j hij => e.monotone hij
  have hm : Measurable (fun d : Fin I.card → ℕ => fun i : I => d (e.symm i)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  simpa only [Function.comp_def,id_eq,t,OrderIso.apply_symm_apply,Finset.restrict_def]
    using (initial_indep_finite_future hc hs t ht).comp measurable_id hm

/-- Independence from the initial accumulated count holds for the entire
future trace at all nonnegative real observation times. Independence from
the full pre-s history is a stronger, separate obligation. -/
theorem initial_indep_futurePath {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    IndepFun (count s) (futurePath s) (clockMeasure c) := by
  let := clockMeasure_probability hc
  exact IndepFun.indepFun_process (measurable_count s) (futureCount_measurable s)
    (initial_indep_finite_set_future hc hs)

end KM.Graphical.ClockShift
