module

public import DetStructures.Path.Continuous
public import DetStructures.Path.Continuous.FDD.Algebra
public import DetStructures.Path.Discrete.FDD
public import DetStructures.Path.ProcessIndependence

/-! Full finite-dimensional laws of the actual exponential-clock / infinite
Markov-trajectory construction. Both the clock increment law and the skeleton
cylinder probabilities are proved for their constructed measures. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped ENNReal BigOperators NNReal

namespace DetStructures.Path
open ContinuousFDD

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The source state of each edge in a finite observed path. -/
def edgeSource {n : ℕ} (x : α) (a : Fin (n+1) → α) : Fin (n+1) → α :=
  Fin.cons x (fun j => a j.castSucc)

theorem trajectoryMeasure_cumulative_fdd (p : α → α → ℝ)
    (hp : ∀ a, CountingProbability (p a)) (x : α) {n : ℕ}
    (d : Fin (n+1) → ℕ) (a : Fin (n+1) → α) :
    trajectoryMeasure p hp x (FDDEvent (Clock.cumulative d) a) =
      ∏ j, ENNReal.ofReal (matrixPower p (d j) (edgeSource x a j) (a j)) := by
  rw [trajectoryMeasure_fdd_ofReal p hp x _ (cumulative_nat_mono d), Fin.prod_univ_succ]
  simp only [cumulative_zero, cumulative_step, Nat.add_sub_cancel_left,
    edgeSource, Fin.cons_zero, Fin.cons_succ]

theorem pathMeasure_fdd_eq_tsum {c : ℝ} (hc : 0 < c)
    (p : α → α → ℝ) (hp : ∀ a, CountingProbability (p a)) (x : α) {n : ℕ}
    (δ : Fin (n+1) → ℝ) (hδ : ∀ j, 0 ≤ δ j) (a : Fin (n+1) → α) :
    pathMeasure c p hp x {ω | ∀ j, timeState (Clock.cumulative δ j) ω = a j} =
      ∑' d : Fin (n+1) → ℕ,
        Clock.clockMeasure c {ω | ∀ j,
          Clock.count (Clock.cumulative δ j) ω = Clock.cumulative d j} *
        trajectoryMeasure p hp x (FDDEvent (Clock.cumulative d) a) := by
  let := Clock.clockMeasure_probability hc
  let A : (Fin (n+1) → ℕ) → Set Clock.Space := fun d =>
    {ω | ∀ j, Clock.count (Clock.cumulative δ j) ω = Clock.cumulative d j}
  let B : (Fin (n+1) → ℕ) → Set (Sample α) := fun d =>
    A d ×ˢ FDDEvent (Clock.cumulative d) a
  have hA (d : Fin (n+1) → ℕ) : MeasurableSet (A d) := by
    simp only [A, ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      (Clock.measurable_count _) (measurableSet_singleton _)
  have hB (d : Fin (n+1) → ℕ) : MeasurableSet (B d) :=
    (hA d).prod (measurableSet_fddEvent _ a)
  have hdisj : Pairwise (fun d e => Disjoint (B d) (B e)) := by
    intro d e hde
    apply Set.disjoint_left.mpr
    rintro ω ⟨hd, _⟩ ⟨he, _⟩
    apply hde
    apply cumulative_nat_injective
    funext j
    exact (hd j).symm.trans (he j)
  have hgood : ∀ᵐ ω ∂pathMeasure c p hp x, Clock.GoodClock ω.1 := by
    change ∀ᵐ ω ∂(Clock.clockMeasure c).prod (trajectoryMeasure p hp x),
      Clock.GoodClock ω.1
    apply (Measure.ae_prod_iff_ae_ae
      (μ := Clock.clockMeasure c) (ν := trajectoryMeasure p hp x)
      (p := fun ω : Sample α => Clock.GoodClock ω.1)
      (Clock.measurableSet_goodClock.preimage measurable_fst)).mpr
    filter_upwards [Clock.ae_goodClock hc] with ω hω
    exact ae_of_all _ fun _ => hω
  have hevent : {ω : Sample α | ∀ j, timeState (Clock.cumulative δ j) ω = a j} =ᵐ[
      pathMeasure c p hp x] ⋃ d, B d := by
    filter_upwards [hgood] with ω hω
    apply propext
    simp only [mem_ofPred_eq, mem_iUnion, B, mem_prod, A, FDDEvent]
    constructor
    · intro ha
      let k : Fin (n+1) → ℕ := fun j => Clock.count (Clock.cumulative δ j) ω.1
      have hk : Monotone k := fun _ _ hij =>
        Clock.count_mono hω (cumulative_real_nonneg δ hδ _) (cumulative_real_mono δ hδ hij)
      let d := incrementsNat k
      have hd : Clock.cumulative d = k := cumulative_incrementsNat k hk
      refine ⟨d, ?_, ?_⟩
      · intro j
        exact (congrFun hd j).symm
      · intro j
        rw [congrFun hd j]
        simpa only [timeState, ite_eq_left hω] using ha j
    · rintro ⟨d, hd, ha⟩ j
      simp only [timeState, ite_eq_left hω]
      rw [hd j]
      exact ha j
  rw [measure_congr hevent, measure_iUnion hdisj hB]
  apply tsum_congr
  intro d
  change (Clock.clockMeasure c).prod (trajectoryMeasure p hp x)
    (A d ×ˢ FDDEvent (Clock.cumulative d) a) = _
  exact Measure.prod_prod _ _

/-- The actual continuous-time finite path law, in interval coordinates. -/
theorem pathMeasure_fdd_intervals {c : ℝ} (hc : 0 < c)
    (p : α → α → ℝ) (hp : ∀ a, CountingProbability (p a)) (x : α) {n : ℕ}
    (δ : Fin (n+1) → ℝ) (hδ : ∀ j, 0 ≤ δ j) (a : Fin (n+1) → α) :
    pathMeasure c p hp x {ω | ∀ j, timeState (Clock.cumulative δ j) ω = a j} =
      ∏ j, ENNReal.ofReal (poissonEvolution c p (δ j) (edgeSource x a j) (a j)) := by
  rw [pathMeasure_fdd_eq_tsum hc p hp x δ hδ a]
  simp_rw [Clock.measure_joint_count hc δ hδ, trajectoryMeasure_cumulative_fdd p hp x,
    ← Finset.prod_mul_distrib]
  rw [tsum_fin_prod (fun j k =>
    ENNReal.ofReal (Real.exp (-c * δ j) * (c * δ j)^k / k.factorial) *
      ENNReal.ofReal (matrixPower p k (edgeSource x a j) (a j)))]
  apply Finset.prod_congr rfl
  intro j _
  exact poisson_mixture_ofReal p hp c (δ j) (mul_nonneg hc.le (hδ j)) _ _

/-- Every ordered real-time cylinder has the actual uniformization FDD mass.
The first time may be positive and repeated observation times are allowed. -/
theorem pathMeasure_fdd {c : ℝ} (hc : 0 < c)
    (p : α → α → ℝ) (hp : ∀ a, CountingProbability (p a)) (x : α) {n : ℕ}
    (times : Fin (n+1) → ℝ≥0) (hmono : Monotone times) (a : Fin (n+1) → α) :
    pathMeasure c p hp x {ω | (fun j => timeState (times j) ω) = a} =
      ENNReal.ofReal (fdd (poissonEvolution c p) (delta x) (fun j => (times j : ℝ)) a) := by
  let δ := intervals (fun j => (times j : ℝ))
  have hδ : ∀ j, 0 ≤ δ j := intervals_nonneg _ (fun j => (times j).coe_nonneg)
    (fun _ _ hij => hmono hij)
  have hcum : Clock.cumulative δ = fun j => (times j : ℝ) := cumulative_intervals _
  have h := pathMeasure_fdd_intervals hc p hp x δ hδ a
  rw [hcum] at h
  have he : {ω : Sample α | (fun j => timeState (times j) ω) = a} =
      {ω | ∀ j, timeState (times j) ω = a j} := by
    ext ω
    exact funext_iff
  rw [he, h]
  rw [fdd_delta, ENNReal.ofReal_mul]
  · rw [ENNReal.ofReal_prod_of_nonneg]
    · rw [Fin.prod_univ_succ]
      simp only [δ, intervals, edgeSource, Fin.cons_zero, Fin.cons_succ]
    · intro j _
      exact ((poissonEvolution_countingProbability hp c _
        (mul_nonneg hc.le (sub_nonneg.mpr (hmono j.castSucc_le_succ)))) _).1 _
  · exact ((poissonEvolution_countingProbability hp c _
      (mul_nonneg hc.le (times 0).coe_nonneg)) _).1 _

/-- The constructed scan path supplies the literal joint FDD law needed for
whole-process coordinate independence. No path-law hypothesis remains. -/
theorem pathMeasure_hasScanFDD (E : Environment) {N : ℕ} (x : Row N) :
    HasScanFDD E x
      (pathMeasure (KM.jointClock E N) (KM.scanStep E) (KM.scanStep_countingProbability E) x)
      (fun t ω => timeState t ω) := by
  intro n times hmono a
  exact pathMeasure_fdd (KM.jointClock_pos E N) (KM.scanStep E)
    (KM.scanStep_countingProbability E) x times hmono a

end DetStructures.Path
