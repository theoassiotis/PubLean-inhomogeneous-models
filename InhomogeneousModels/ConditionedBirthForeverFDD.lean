module

public import InhomogeneousModels.ConditionedBirthForeverFDDClock

/-! Ordered finite-history laws of the actual process conditioned on
infinite survival, with the survival probability explicitly identified. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology NNReal

namespace InhomogeneousModels.ConditionedBirth
open DetStructures.Path DetStructures.Path.ContinuousFDD

def ObservationEvent {n m : ℕ} (times : Fin (m+1) → ℝ≥0)
    (a : Fin (m+1) → W n) : Set (ActualSample n) :=
  {ω | ∀ j, timeState (times j) ω = (a j).val}

def killedFDDWeight {n m : ℕ} (b : Fin n → Rates) (x : W n)
    (times : Fin (m+1) → ℝ≥0) (a : Fin (m+1) → W n) : ℝ :=
  killedMass b (times 0) x (a 0) * ∏ j : Fin m,
    killedMass b ((times j.succ : ℝ) - times j.castSucc) (a j.castSucc) (a j.succ)

/-- The original independent path law, observed at ordered real times and
required to survive forever. Repeated observation times are allowed. -/
theorem actualMeasure_forever_fdd {n m : ℕ} (b : Fin n → Rates) (x : W n)
    (times : Fin (m+1) → ℝ≥0) (ht : Monotone times) (a : Fin (m+1) → W n) :
    (actualMeasure b x).real (ObservationEvent times a ∩ ForeverEvent n) =
      killedFDDWeight b x times a * (actualMeasure b (a (Fin.last m))).real (ForeverEvent n) := by
  let δ := intervals (fun j => (times j : ℝ))
  have hδ : ∀ j, 0 ≤ δ j := intervals_nonneg _ (fun j => (times j).coe_nonneg)
    (fun _ _ hij => ht hij)
  have hcum : Clock.cumulative δ = fun j => (times j : ℝ) := cumulative_intervals _
  have h := actualMeasure_forever_fdd_intervals b x δ hδ a
  rw [hcum] at h
  have hK (j : Fin (m+1)) : 0 ≤ killedMass b (δ j) (edgeSource x a j) (a j) := by
    rw [← killedMass_eq_path_probability b _ (hδ j) (edgeSource x a j) (a j)]
    exact measureReal_nonneg
  rw [measureReal_def]
  change ((actualMeasure b x)
    {ω | (∀ j, timeState (times j) ω = (a j).val) ∧ ω ∈ ForeverEvent n}).toReal = _
  rw [h,ENNReal.toReal_mul,ENNReal.toReal_prod]
  simp_rw [ENNReal.toReal_ofReal (hK _)]
  rw [Fin.prod_univ_succ]
  rfl

/-- The complete ordered finite-dimensional law under literal infinite
survival conditioning, with its true terminal survival reweight. -/
theorem foreverConditionedMeasure_fdd {n m : ℕ} (b : Fin n → Rates) (x : W n)
    (times : Fin (m+1) → ℝ≥0) (ht : Monotone times) (a : Fin (m+1) → W n) :
    (foreverConditionedMeasure b x).real (ObservationEvent times a) =
      killedFDDWeight b x times a *
        ((actualMeasure b (a (Fin.last m))).real (ForeverEvent n) /
          (actualMeasure b x).real (ForeverEvent n)) := by
  rw [measureReal_def,foreverConditionedMeasure,
    ProbabilityTheory.cond_apply (measurableSet_foreverEvent n),inter_comm,
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  change ((actualMeasure b x).real (ForeverEvent n))⁻¹ *
    (actualMeasure b x).real (ObservationEvent times a ∩ ForeverEvent n) = _
  rw [actualMeasure_forever_fdd b x times ht a]
  ring

/-- Substitution of an independently established survival formula into the
actual ordered conditional FDD. No process-law hypothesis remains. -/
theorem foreverConditionedMeasure_fdd_of_survival {n m : ℕ} (b : Fin n → Rates)
    (h : W n → ℝ) (hh : ∀ z, (actualMeasure b z).real (ForeverEvent n) = h z)
    (x : W n) (times : Fin (m+1) → ℝ≥0) (ht : Monotone times) (a : Fin (m+1) → W n) :
    (foreverConditionedMeasure b x).real (ObservationEvent times a) =
      killedFDDWeight b x times a * (h (a (Fin.last m)) / h x) := by
  rw [foreverConditionedMeasure_fdd b x times ht a,hh,hh]

private theorem monotone_snoc_times {m : ℕ} (times : Fin (m+1) → ℝ≥0)
    (ht : Monotone times) (t : ℝ≥0) (hlt : times (Fin.last m) ≤ t) :
    Monotone (Fin.snoc times t) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last] using hlt
  | cast i =>
    simpa only [← Fin.castSucc_succ,Fin.snoc_castSucc] using ht i.castSucc_le_succ

private theorem killedFDDWeight_snoc {n m : ℕ} (b : Fin n → Rates) (x : W n)
    (times : Fin (m+1) → ℝ≥0) (a : Fin (m+1) → W n) (t : ℝ≥0) (y : W n) :
    killedFDDWeight b x (Fin.snoc times t) (Fin.snoc a y) =
      killedFDDWeight b x times a *
        killedMass b ((t : ℝ) - times (Fin.last m)) (a (Fin.last m)) y := by
  unfold killedFDDWeight
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_apply_zero,← Fin.castSucc_succ,Fin.snoc_castSucc,
    Fin.succ_last,Fin.snoc_last]
  ring

                                                                       
                                                                            
                                                                           
theorem foreverConditionedMeasure_history_next {n m : ℕ} (b : Fin n → Rates)
    (h : W n → ℝ) (hh : ∀ z, (actualMeasure b z).real (ForeverEvent n) = h z)
    (x : W n) (times : Fin (m+1) → ℝ≥0) (ht : Monotone times) (a : Fin (m+1) → W n)
    (t : ℝ≥0) (hlt : times (Fin.last m) ≤ t) (y : W n)
    (hz : h (a (Fin.last m)) ≠ 0) :
    (foreverConditionedMeasure b x).real
      (ObservationEvent times a ∩ {ω | timeState t ω = y.val}) =
      (foreverConditionedMeasure b x).real (ObservationEvent times a) *
        (killedMass b ((t : ℝ) - times (Fin.last m)) (a (Fin.last m)) y *
          (h y / h (a (Fin.last m)))) := by
  have he : ObservationEvent times a ∩ {ω : ActualSample n | timeState t ω = y.val} =
      ObservationEvent (Fin.snoc times t) (Fin.snoc a y) := by
    ext ω
    simp only [mem_inter_iff,ObservationEvent,mem_ofPred_eq,Fin.forall_iff_castSucc,
      Fin.snoc_last,Fin.snoc_castSucc]
    exact and_comm
  rw [he,foreverConditionedMeasure_fdd_of_survival b h hh x _
    (monotone_snoc_times times ht t hlt),foreverConditionedMeasure_fdd_of_survival b h hh x times ht,
    killedFDDWeight_snoc,Fin.snoc_last]
  field_simp

/-- Doob transition formed from the independently defined killed clock
kernel and an explicitly identified positive survival function. -/
def survivalDoobKernel {n : ℕ} (b : Fin n → Rates) (h : W n → ℝ)
    (t : ℝ) (x y : W n) : ℝ := killedMass b t x y * (h y / h x)

private theorem survival_ratio_chain {α : Type*} (h : α → ℝ) {m : ℕ}
    (a : Fin (m+1) → α) (ha : ∀ i, h (a i) ≠ 0) :
    h (a 0) * (∏ j : Fin m, h (a j.succ) / h (a j.castSucc)) = h (a (Fin.last m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc,← mul_assoc]
    have hh := ih (fun j : Fin (m+1) => a j.castSucc) (fun j => ha j.castSucc)
    simp only [← Fin.castSucc_succ,Fin.castSucc_zero] at hh ⊢
    rw [hh]
    simp only [Fin.succ_last]
    exact mul_div_cancel₀ _ (ha _)

/-- The telescoping survival reweight equals the complete FDD product of
the Doob transition, for every ordered test vector. -/
theorem killedFDDWeight_reweight_eq_fdd {n m : ℕ} (b : Fin n → Rates)
    (h : W n → ℝ) (hh : ∀ z, h z ≠ 0) (x : W n)
    (times : Fin (m+1) → ℝ≥0) (a : Fin (m+1) → W n) :
    killedFDDWeight b x times a * (h (a (Fin.last m)) / h x) =
      DetStructures.fdd (survivalDoobKernel b h) (DetStructures.delta x)
        (fun j => (times j : ℝ)) a := by
  rw [DetStructures.Path.fdd_delta]
  simp only [survivalDoobKernel,Finset.prod_mul_distrib]
  have htel : (h (a 0) / h x) *
      (∏ j : Fin m, h (a j.succ) / h (a j.castSucc)) = h (a (Fin.last m)) / h x := by
    calc
      _ = (h (a 0) * ∏ j : Fin m, h (a j.succ) / h (a j.castSucc)) / h x := by ring
      _ = _ := by rw [survival_ratio_chain h a (fun i => hh (a i))]
  rw [← htel]
  unfold killedFDDWeight
  ring

/-- Full actual finite-dimensional identification of the process conditioned
on infinite survival with its Doob transition probabilities. -/
theorem foreverConditionedMeasure_fdd_doob {n m : ℕ} (b : Fin n → Rates)
    (h : W n → ℝ) (hh : ∀ z, (actualMeasure b z).real (ForeverEvent n) = h z)
    (hpos : ∀ z, 0 < h z) (x : W n)
    (times : Fin (m+1) → ℝ≥0) (ht : Monotone times) (a : Fin (m+1) → W n) :
    (foreverConditionedMeasure b x).real (ObservationEvent times a) =
      DetStructures.fdd (survivalDoobKernel b h) (DetStructures.delta x)
        (fun j => (times j : ℝ)) a := by
  rw [foreverConditionedMeasure_fdd_of_survival b h hh x times ht a,
    killedFDDWeight_reweight_eq_fdd b h (fun z => (hpos z).ne')]

end InhomogeneousModels.ConditionedBirth
