module
public import KM.Graphical.NaturalGraphicalStabilization
public import KM.Graphical.FiniteGraphicalFDD
/-! Actual evaluation-path law for natural reflecting half-line graphical
trajectories, with source minimal-kernel finite-dimensional distributions.
No process-law or Markov premise is assumed. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
namespace KM.Graphical.NaturalGraphicalFDD
open FiniteFlow InfiniteFlow FiniteGraphicalLaw FiniteLyapunov NaturalGraphicalStabilization

/-- Actual shared-clock trajectory, on the nonnegative evaluation space. -/
def pathMap (R : Rates) (n : ℕ) : Sample → (ℝ≥0 → ℤ) :=
  fun ω t => flow R 0 t n ω

theorem pathMap_measurable (R : Rates) (n : ℕ) : Measurable (pathMap R n) :=
  Measurable.of_eval fun t => flow_measurable R 0 t n

/-- Actual natural-rate primal graphical path law. -/
def pathLaw (R : Rates) (n : ℕ) : Measure (ℝ≥0 → ℤ) :=
  (law R).map (pathMap R n)

instance pathLaw_probability (R : Rates) (n : ℕ) : IsProbabilityMeasure (pathLaw R n) := by
  unfold pathLaw
  infer_instance

@[simp] theorem pathMap_zero (R : Rates) (n : ℕ) (ω : Sample) : pathMap R n ω 0=n :=
  flow_same_time R 0 n ω

theorem forward_flow_nonneg {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {ω : Sample} (hg : ForwardGood R ω) (n : ℕ) (t : ℝ) : 0 ≤ flow R 0 t n ω := by
  by_cases ht : 0 ≤ t
  · obtain ⟨K,hK⟩ := exists_nat_gt t
    obtain ⟨B,hB⟩ := hg.2 n K
    rw [hB t ht hK.le]
    exact finite_halfLine_nonneg R hR hL (box B) 0 t n ω
  · rw [flow_before R 0 t (not_le.mp ht).le n ω]
    exact Nat.cast_nonneg n

/-- Actual initial value, half-line support and càdlàg real-time extension
hold simultaneously for every natural initial site. -/
theorem ae_path_properties (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hN : NaturalHalfLine R) : ∀ᵐ ω ∂law R, ∀ n : ℕ,
      pathMap R n ω 0=(n : ℤ) ∧
      (∀ t : ℝ, 0 ≤ flow R 0 t n ω) ∧ IsCadlag (fun t : ℝ => flow R 0 t n ω) := by
  filter_upwards [ae_forwardGood R hR hL hN] with ω hg
  intro n
  exact ⟨pathMap_zero R n ω,forward_flow_nonneg hR hL hg n,forward_flow_isCadlag hg n⟩

def History (R : Rates) {k : ℕ} (times : Fin k → ℝ≥0) (a : Fin k → ℕ) (n : ℕ) (ω : Sample) : Prop :=
  ∀ i, flow R 0 (times i) n ω=(a i : ℤ)

theorem measurableSet_history (R : Rates) {k : ℕ} (times : Fin k → ℝ≥0) (a : Fin k → ℕ) (n : ℕ) :
    MeasurableSet {ω | History R times a n ω} := by
  simp only [History,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (flow_measurable R 0 (times i) n) (measurableSet_singleton (a i : ℤ))

/-- Literal source minimal-kernel product along an ordered natural history. -/
def fddWeight (R : Rates) {k : ℕ} (times : Fin (k+1) → ℝ≥0) (a : Fin (k+1) → ℕ) (n : ℕ) : ℝ :=
  KM.transition R false (times 0) ⟨n,Or.inr (Nat.cast_nonneg n)⟩ ⟨a 0,Or.inr (Nat.cast_nonneg _)⟩ *
    ∏ i : Fin k, KM.transition R false (times i.succ-times i.castSucc : ℝ≥0)
      ⟨a i.castSucc,Or.inr (Nat.cast_nonneg _)⟩ ⟨a i.succ,Or.inr (Nat.cast_nonneg _)⟩

def FiniteHistory (R : Rates) (B : ℕ) {k : ℕ} (times : Fin k → ℝ≥0) (a : Fin k → ℕ)
    (n : ℕ) (ω : Sample) : Prop := ∀ i, finite R (box B) 0 (times i) n ω=(a i : ℤ)

theorem finite_history_probability_tendsto (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {k : ℕ}
    (times : Fin (k+1) → ℝ≥0) (ht : Monotone times) (a : Fin (k+1) → ℕ) (n : ℕ) :
    Tendsto (fun B : ℕ => law R {ω | FiniteHistory R B times a n ω}) atTop
      (𝓝 (law R {ω | History R times a n ω})) := by
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (measurableSet_history R times a n)
  · intro B
    simp only [FiniteHistory,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (finite_measurable R (box B) 0 (times i) n) (measurableSet_singleton (a i : ℤ))
  · filter_upwards [ae_horizon_stabilization R hR hL hN (times (Fin.last k)) (times (Fin.last k)).2 n] with ω hω
    obtain ⟨B,_,hstab,hflow⟩ := hω
    filter_upwards [eventually_ge_atTop B] with N hN
    change (∀ i,finite R (box N) 0 (times i) n ω=(a i : ℤ)) ↔ ∀ i,flow R 0 (times i) n ω=(a i : ℤ)
    apply forall_congr'
    intro i
    rw [hstab N hN (times i) (times i).2 (ht (Fin.le_last i)),hflow (times i) (times i).2 (ht (Fin.le_last i))]

def finiteWeight (R : Rates) (B : ℕ) {k : ℕ} (times : Fin (k+1) → ℝ≥0) (a : Fin (k+1) → ℕ) (n : ℕ) : ℝ :=
  KM.finiteTransition R false B (times 0) n (a 0) *
    ∏ i : Fin k, KM.finiteTransition R false B (times i.succ-times i.castSucc : ℝ≥0)
      (a i.castSucc) (a i.succ)

theorem finiteWeight_tendsto (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {k : ℕ} (times : Fin (k+1) → ℝ≥0) (a : Fin (k+1) → ℕ) (n : ℕ) :
    Tendsto (fun B : ℕ => finiteWeight R B times a n) atTop (𝓝 (fddWeight R times a n)) := by
  apply Filter.Tendsto.mul
  · exact BoundedRateLocalization.finiteTransition_tendsto hR hL false (times 0) (times 0).2
      ⟨n,Or.inr (Nat.cast_nonneg n)⟩ ⟨a 0,Or.inr (Nat.cast_nonneg _)⟩
  · apply tendsto_finsetProd
    intro i hi
    exact BoundedRateLocalization.finiteTransition_tendsto hR hL false
      (times i.succ-times i.castSucc : ℝ≥0) (NNReal.coe_nonneg _)
      ⟨a i.castSucc,Or.inr (Nat.cast_nonneg _)⟩ ⟨a i.succ,Or.inr (Nat.cast_nonneg _)⟩

theorem finiteWeight_nonneg (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (B : ℕ) {k : ℕ} (times : Fin (k+1) → ℝ≥0) (a : Fin (k+1) → ℕ) (n : ℕ) :
    0 ≤ finiteWeight R B times a n := by
  apply mul_nonneg
  · exact BoundedRateLocalization.finiteTransition_nonneg hR hL false B (times 0) (times 0).2 n (a 0)
  · exact Finset.prod_nonneg fun i _ => BoundedRateLocalization.finiteTransition_nonneg hR hL false B
      (times i.succ-times i.castSucc : ℝ≥0) (NNReal.coe_nonneg _) (a i.castSucc) (a i.succ)

theorem ofReal_finiteWeight (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (B : ℕ) {k : ℕ} (times : Fin (k+1) → ℝ≥0) (a : Fin (k+1) → ℕ) (n : ℕ) :
    ENNReal.ofReal (finiteWeight R B times a n)=
      ENNReal.ofReal (KM.finiteTransition R false B (times 0) n (a 0)) *
        ∏ i : Fin k, ENNReal.ofReal (KM.finiteTransition R false B
          (times i.succ-times i.castSucc : ℝ≥0) (a i.castSucc) (a i.succ)) := by
  rw [finiteWeight,ENNReal.ofReal_mul
    (BoundedRateLocalization.finiteTransition_nonneg hR hL false B (times 0) (times 0).2 n (a 0))]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => BoundedRateLocalization.finiteTransition_nonneg hR hL false B
    (times i.succ-times i.castSucc : ℝ≥0) (NNReal.coe_nonneg _) (a i.castSucc) (a i.succ))]

/-- All finitely many natural history labels are eventually live in the
signed source boxes. -/
theorem eventually_labels_live {k : ℕ} (a : Fin k → ℕ) (n : ℕ) :
    ∀ᶠ B : ℕ in atTop, n ≤ B ∧ ∀ i, a i ≤ B := by
  filter_upwards [eventually_ge_atTop (max n (Finset.univ.sup a))] with B hB
  refine ⟨(le_max_left _ _).trans hB,?_⟩
  intro i
  exact (Finset.le_sup (Finset.mem_univ i)).trans ((le_max_right _ _).trans hB)

/-- The actual finite history has its source killed-kernel product as
soon as the box contains all observed natural labels. -/
theorem finite_history_eventually_eq_weight (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {k : ℕ} (times : Fin (k+1) → ℝ≥0) (ht : Monotone times)
    (a : Fin (k+1) → ℕ) (n : ℕ) :
    (fun B : ℕ => law R {ω | FiniteHistory R B times a n ω}) =ᶠ[atTop]
      (fun B => ENNReal.ofReal (finiteWeight R B times a n)) := by
  filter_upwards [eventually_labels_live a n] with B hB
  have hp := FiniteGraphicalFDD.source_history_probability R hR B times ht
    (fun i => naturalLabel B (a i)) (naturalLabel B n)
  have hn : boxSite B (naturalLabel B n)=(n : ℤ) := by
    rw [boxSite_naturalLabel,Nat.min_eq_left hB.1]
  have ha (i : Fin (k+1)) : boxSite B (naturalLabel B (a i))=(a i : ℤ) := by
    rw [boxSite_naturalLabel,Nat.min_eq_left (hB.2 i)]
  simp_rw [hn,ha] at hp
  rw [ofReal_finiteWeight R hR hL B times a n]
  exact hp

/-- Actual graphical finite-dimensional laws are the literal source
minimal-kernel products for arbitrary positive natural half-line rates.
Repeated times and a zero or positive first observation time are allowed. -/
theorem history_probability (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {k : ℕ}
    (times : Fin (k+1) → ℝ≥0) (ht : Monotone times) (a : Fin (k+1) → ℕ) (n : ℕ) :
    law R {ω | History R times a n ω}=ENNReal.ofReal (fddWeight R times a n) := by
  have hactual := finite_history_probability_tendsto R hR hL hN times ht a n
  have hweight := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (finiteWeight_tendsto R hR hL times a n)
  exact tendsto_nhds_unique (hactual.congr' (finite_history_eventually_eq_weight R hR hL times ht a n)) hweight

/-- The actual natural-rate graphical evaluation-path law has the full
source Markov finite-dimensional distributions. -/
theorem pathLaw_fdd (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) {k : ℕ}
    (times : Fin (k+1) → ℝ≥0) (ht : Monotone times) (a : Fin (k+1) → ℕ) (n : ℕ) :
    pathLaw R n {f | ∀ i, f (times i)=(a i : ℤ)}=ENNReal.ofReal (fddWeight R times a n) := by
  have hm : MeasurableSet {f : ℝ≥0 → ℤ | ∀ i, f (times i)=(a i : ℤ)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_pi_apply (times i)) measurable_const
  rw [pathLaw,Measure.map_apply (pathMap_measurable R n) hm]
  exact history_probability R hR hL hN times ht a n

end KM.Graphical.NaturalGraphicalFDD
