module
public import KM.Graphical.FiniteGraphicalGeneral

/-! Actual finite-driver observation laws, derived from the independent
Poisson past and future and actual chronological arrow composition. Source
finite killed matrix kernels are used only for live signed-box endpoints;
outside states of the finite driver remain frozen rather than discarded.
Both source lattices and arbitrary positive rate arrays are included. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.FiniteGraphicalFDD
open ClockPastFuture FlowShift FutureFlowIndependence PastFlowFactorization FiniteFlow InfiniteFlow FiniteGraphicalLaw

/-- Actual finite-driver history. -/
def History (R : Rates) (sites : Finset ℤ) {n : ℕ} (times : Fin n → ℝ≥0)
    (a : Fin n → ℤ) (x : ℤ) (ω : Sample) : Prop :=
  ∀ i, finite R sites 0 (times i) x ω = a i

theorem measurableSet_history (R : Rates) (sites : Finset ℤ) {n : ℕ}
    (times : Fin n → ℝ≥0) (a : Fin n → ℤ) (x : ℤ) :
    MeasurableSet {ω | History R sites times a x ω} := by
  simp only [History,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_eq_fun (finite_measurable R sites 0 (times i) x) measurable_const

/-- Measurable finite history reconstructed from the actual complete past
count field. The field completion is used only through times at most s. -/
def pastHistory (R : Rates) (sites : Finset ℤ) (s : ℝ≥0) {n : ℕ}
    (times : Fin n → ℝ≥0) (a : Fin n → ℤ) (x : ℤ) : Set (TransitionSemigroup.PastFieldSpace s) :=
  {F | ∀ i, finite R sites 0 (times i) x (completedField s F) = a i}

theorem pastHistory_measurable (R : Rates) (sites : Finset ℤ) (s : ℝ≥0) {n : ℕ}
    (times : Fin n → ℝ≥0) (a : Fin n → ℤ) (x : ℤ) :
    MeasurableSet (pastHistory R sites s times a x) := by
  simp only [pastHistory,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun
    ((finite_measurable R sites 0 (times i) x).comp (completedField_measurable s)) measurable_const

theorem ae_pastHistory (R : Rates) (sites : Finset ℤ) (s : ℝ≥0) {n : ℕ}
    (times : Fin n → ℝ≥0) (ht : ∀ i, times i ≤ s) (a : Fin n → ℤ) (x : ℤ) :
    ∀ᵐ ω ∂law R, pastField s ω ∈ pastHistory R sites s times a x ↔ History R sites times a x ω := by
  filter_upwards [ae_noSimultaneous R,ae_all_good R] with ω hn hω
  have he (i : Fin n) : finite R sites 0 (times i) x (completedField s (pastField s ω)) =
      finite R sites 0 (times i) x ω := by
    rw [completedField_pastField s hω]
    exact (finite_prefixField_eq s hn hω sites le_rfl (ht i) x).symm
  simp only [pastHistory,History,Set.mem_ofPred_eq,he]

/-- Actual last-step factorization of any finite ordered history. No
finite-driver Markov property is an input to this theorem. -/
theorem history_last_step (R : Rates) (sites : Finset ℤ) {n : ℕ}
    (times : Fin (n+1) → ℝ≥0) (ht : Monotone times) (a : Fin (n+1) → ℤ)
    (T : ℝ≥0) (hT : times (Fin.last n) ≤ T) (x y : ℤ) :
    law R {ω | History R sites times a x ω ∧ finite R sites 0 T x ω=y} =
      law R {ω | History R sites times a x ω} *
        FiniteGraphicalLaw.transition R sites (T-times (Fin.last n) : ℝ≥0) (a (Fin.last n)) {y} := by
  let s := times (Fin.last n)
  let z := a (Fin.last n)
  let H := pastHistory R sites s times a x
  let F := futureFiniteMap R sites s (T-s)
  have htime : (s : ℝ)+(T-s : ℝ≥0) = T := by rw [NNReal.coe_sub hT]; ring
  have hm : MeasurableSet {f : ℤ → ℤ | f z=y} :=
    measurableSet_eq_fun (measurable_pi_apply z) measurable_const
  have hi := (pastField_indep_futureFiniteMap R sites s (T-s)).measure_inter_preimage_eq_mul
    H {f : ℤ → ℤ | f z=y} (pastHistory_measurable R sites s times a x) hm
  have hp := ae_pastHistory R sites s times (fun i => ht (Fin.le_last i)) a x
  have he : {ω | History R sites times a x ω ∧ finite R sites 0 T x ω=y} =ᵐ[law R]
      ((pastField s) ⁻¹' H ∩ F ⁻¹' {f : ℤ → ℤ | f z=y}) := by
    filter_upwards [hp,ae_noSimultaneous R] with ω hh hn
    apply propext
    have hc := finite_comp hn sites s.2 (show (s : ℝ) ≤ (T : ℝ) from hT) x
    change (History R sites times a x ω ∧ finite R sites 0 T x ω=y) ↔
      (pastField s ω ∈ H ∧ finite R sites s ((s : ℝ)+(T-s : ℝ≥0)) z ω=y)
    rw [htime]
    constructor
    · rintro ⟨hH,hY⟩
      refine ⟨hh.mpr hH,?_⟩
      have hl : finite R sites 0 s x ω=z := hH (Fin.last n)
      exact (congrArg (fun w : ℤ => finite R sites (s : ℝ) (T : ℝ) w ω) hl).symm.trans (hc.symm.trans hY)
    · rintro ⟨hH,hY⟩
      have hH' := hh.mp hH
      refine ⟨hH',?_⟩
      have hl : finite R sites 0 s x ω=z := hH' (Fin.last n)
      exact hc.trans ((congrArg (fun w : ℤ => finite R sites (s : ℝ) (T : ℝ) w ω) hl).trans hY)
  rw [measure_congr he,hi]
  congr 1
  · apply measure_congr
    filter_upwards [hp] with ω hh
    exact propext hh
  · exact futureFiniteMap_mass R sites s (T-s) z y

/-- Product of genuine finite-driver transition probabilities. -/
def fddMass (R : Rates) (sites : Finset ℤ) {n : ℕ} (times : Fin (n+1) → ℝ≥0)
    (a : Fin (n+1) → ℤ) (x : ℤ) : ℝ≥0∞ :=
  FiniteGraphicalLaw.transition R sites (times 0) x {a 0} *
    ∏ i : Fin n, FiniteGraphicalLaw.transition R sites (times i.succ-times i.castSucc : ℝ≥0)
      (a i.castSucc) {a i.succ}

/-- Full actual finite-driver FDD for arbitrary rates and sites, including
repeated times and positive first observation times. -/
theorem history_probability (R : Rates) (sites : Finset ℤ) {n : ℕ}
    (times : Fin (n+1) → ℝ≥0) (ht : Monotone times) (a : Fin (n+1) → ℤ) (x : ℤ) :
    law R {ω | History R sites times a x ω} = fddMass R sites times a x := by
  induction n with
  | zero =>
    simp only [fddMass,Fin.prod_univ_zero,mul_one]
    rw [transition_apply R sites (times 0) x (measurableSet_singleton (a 0))]
    congr 1
    ext ω
    exact Fin.forall_fin_one
  | succ n ih =>
    let earlier : Fin (n+1) → ℝ≥0 := fun i => times i.castSucc
    let labels : Fin (n+1) → ℤ := fun i => a i.castSucc
    have hmono : Monotone earlier := fun i j hij => ht (by exact hij)
    have hT : earlier (Fin.last n) ≤ times (Fin.last (n+1)) := ht (Fin.le_last _)
    have he : {ω | History R sites times a x ω} =
        {ω | History R sites earlier labels x ω ∧
          finite R sites 0 (times (Fin.last (n+1))) x ω = a (Fin.last (n+1))} := by
      ext ω
      exact Fin.forall_fin_succ'
    rw [he,history_last_step R sites earlier hmono labels _ hT,ih earlier hmono labels]
    simp only [fddMass,Fin.prod_univ_castSucc,earlier,labels,Fin.castSucc_zero,
      Fin.castSucc_succ,Fin.succ_last,mul_assoc]

/-- Actual finite-driver probabilities at live box endpoints are the exact
source finite killed entries. Outside observations are excluded here. -/
theorem signed_transition_eq_finiteTransition (R : Rates) (hR : PositiveRates R) (B : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (i j : Fin (2*B+1)) :
    FiniteGraphicalLaw.transition R (signedSites B) t (boxSite B i) {boxSite B j} =
      ENNReal.ofReal (KM.finiteTransition R false B t (boxSite B i) (boxSite B j)) := by
  rw [transition_apply _ _ _ _ (measurableSet_singleton _)]
  simp only [Set.mem_singleton_iff]
  rw [FiniteGraphicalGeneral.finiteTransition_eq_actual_finite_probability R hR B t ht i j]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

/-- Actual finite positive-rate source FDD on live signed-box observations.
The underlying driver still has its literal frozen-outside boundary behavior. -/
theorem source_history_probability (R : Rates) (hR : PositiveRates R) (B : ℕ) {n : ℕ}
    (times : Fin (n+1) → ℝ≥0) (ht : Monotone times)
    (a : Fin (n+1) → Fin (2*B+1)) (x : Fin (2*B+1)) :
    law R {ω | ∀ i, finite R (signedSites B) 0 (times i) (boxSite B x) ω=boxSite B (a i)} =
      ENNReal.ofReal (KM.finiteTransition R false B (times 0) (boxSite B x) (boxSite B (a 0))) *
        ∏ i : Fin n, ENNReal.ofReal (KM.finiteTransition R false B
          (times i.succ-times i.castSucc : ℝ≥0) (boxSite B (a i.castSucc)) (boxSite B (a i.succ))) := by
  have hp := history_probability R (signedSites B) times ht (fun i => boxSite B (a i)) (boxSite B x)
  rw [fddMass,signed_transition_eq_finiteTransition R hR B (times 0) (times 0).2 x (a 0)] at hp
  simp_rw [signed_transition_eq_finiteTransition R hR B
    (times _-times _ : ℝ≥0) (by positivity)] at hp
  exact hp

end KM.Graphical.FiniteGraphicalFDD
