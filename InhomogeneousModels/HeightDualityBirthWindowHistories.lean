module

public import InhomogeneousModels.HeightDualityBirthWindowClock

/-! Actual window histories, obtained by contraction of every chronological
interval in the constructed arbitrary-start array process. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators NNReal ENNReal
namespace InhomogeneousModels.HeightDualityBirthWindow

                                                                                 
theorem fdd_eq_history {S : Type*} (p : ℝ → S → S → ℝ) (x : S) {m : ℕ}
    (times : Fin (m+1) → ℝ≥0) (htimes : Monotone times) (states : Fin (m+1) → S) :
    DetStructures.fdd p (DetStructures.delta x) (fun j => (times j : ℝ)) states =
      finiteHistoryWeight (fun s t : ℝ≥0 => p ((t-s : ℝ≥0) : ℝ)) x times states := by
  rw [DetStructures.Path.fdd_delta]
  simp only [finiteHistoryWeight,tsub_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [NNReal.coe_sub (htimes j.castSucc_le_succ)]

theorem birth_fdd_lumping {K L D N : ℕ} (hN : K+L ≤ N) (b : ℕ → Rates)
    (z : Array N) {m : ℕ} (times : Fin (m+1) → ℝ≥0) (htimes : Monotone times)
    (states : Fin (m+1) → State K L D) :
    HasSum (fun a : Fin (m+1) → Array N =>
      if (fun j => observe hN (a j))=states then
        DetStructures.fdd (LevelBirthArray.birth b) (DetStructures.delta z)
          (fun j => (times j : ℝ)) a else 0)
      (DetStructures.fdd (birth b) (DetStructures.delta (observe hN z))
        (fun j => (times j : ℝ)) states) := by
  have hlump (t : ℝ) (ht : 0 ≤ t) (x : Array N) (v : State K L D) :
      HasSum (fun y => if observe hN y=v then LevelBirthArray.birth b t x y else 0)
        (birth b t (observe hN x) v) := by
    have hp := LevelBirthArray.birth_countingProbability b t ht x
    have hs : Summable (fun y => if observe hN y=v then LevelBirthArray.birth b t x y else 0) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> first | exact hp.1 _ | exact le_rfl)
        (fun _ => by split_ifs <;> first | exact le_rfl | exact hp.1 _) hp.2.1
    convert hs.hasSum using 1
    calc
      _ = DetStructures.countingPushforward (observe hN) (LevelBirthArray.birth b t x) v :=
        (birth_projection hN b t ht x v).symm
      _ = _ := by
        unfold DetStructures.countingPushforward
        apply tsum_congr
        intro y
        by_cases hy : observe hN y=v <;> simp [hy]
  have h := DetStructures.MarkovFunctions.fdd_projection_lumping_hasSum (observe hN)
    (LevelBirthArray.birth b) (birth b) (LevelBirthArray.birth_countingProbability b)
    (birth_probability b) (fun t ht x v => by
      convert hlump t ht x v using 1
      funext y
      by_cases hy : observe hN y=v <;> simp [hy]) (DetStructures.delta_countingProbability z)
    m (fun j => (times j : ℝ)) (fun j => (times j).coe_nonneg) (fun _ _ hij => htimes hij) states
  have hdelta : DetStructures.countingPushforward (observe (D:=D) hN) (DetStructures.delta z) =
      DetStructures.delta (observe hN z) := by
    funext v
    exact DetStructures.countingPushforward_delta _ _ _
  rw [hdelta] at h
  convert h using 1
  funext a
  by_cases hh : (fun j => observe hN (a j))=states <;> simp at hh ⊢

/-- Full finite-time observed cylinders of the actual arbitrary-start array
realization, with cemetery absorption and exact prescribed initial window. -/
theorem realization_observe_fdd {K L D N : ℕ} (hN : K+L ≤ N) (b : ℕ → Rates)
    (x : InfiniteArray) (m : ℕ) (times : Fin (m+1) → ℝ≥0)
    (states : Fin (m+1) → State K L D) (htimes : Monotone times) :
    (HeightDualityBirthPath.depthMeasure b x)
      {ω | ∀ j, observe hN ((HeightDualityBirthPath.realization ω (times j)).truncate N)=states j} =
      ENNReal.ofReal (DetStructures.fdd (birth b) (DetStructures.delta (observe hN (x.truncate N)))
        (fun j => (times j : ℝ)) states) := by
  let obs : DetStructures.ArrayPath.TraceDepthTrajectory → (Fin (m+1) → Array N) :=
    fun ω j => (HeightDualityBirthPath.realization ω (times j)).truncate N
  have htrunc : Measurable (fun z : InfiniteArray => z.truncate N) :=
    (comap_measurable _).mono (le_iSup
      (fun M : ℕ => MeasurableSpace.comap (fun z : InfiniteArray => z.truncate M) ⊤) N) le_rfl
  have hobs : Measurable obs := Measurable.of_eval fun j =>
    htrunc.comp ((measurable_pi_apply (times j)).comp HeightDualityBirthPath.measurable_realization)
  let π : (Fin (m+1) → Array N) → (Fin (m+1) → State K L D) := fun a j => observe hN (a j)
  have hπ : Measurable π := measurable_of_countable _
  let S : Set (Fin (m+1) → Array N) := π ⁻¹' {states}
  have hS : MeasurableSet S := hπ (measurableSet_singleton states)
  have hd (a : Fin (m+1) → Array N) :
      ((HeightDualityBirthPath.depthMeasure b x).map obs) {a} =
        ENNReal.ofReal (DetStructures.fdd (LevelBirthArray.birth b) (DetStructures.delta (x.truncate N))
          (fun j => (times j : ℝ)) a) := by
    rw [Measure.map_apply hobs (measurableSet_singleton a)]
    have he : obs ⁻¹' {a} = {ω | ∀ j, (HeightDualityBirthPath.realization ω (times j)).truncate N=a j} := by
      ext ω
      simp only [mem_preimage,mem_singleton_iff,mem_ofPred_eq,funext_iff,obs]
    rw [he,fdd_eq_history (LevelBirthArray.birth b) (x.truncate N) times htimes]
    have h := HeightDualityBirthPath.realization_cylinder b x N m times a htimes
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans (congrArg ENNReal.ofReal h)
  have hfiltered (a : Fin (m+1) → Array N) :
      0 ≤ if π a=states then DetStructures.fdd (LevelBirthArray.birth b) (DetStructures.delta (x.truncate N))
        (fun j => (times j : ℝ)) a else 0 := by
    split_ifs
    · exact (DetStructures.MarkovFunctions.fdd_countingProbability (LevelBirthArray.birth b)
        (LevelBirthArray.birth_countingProbability b) (DetStructures.delta_countingProbability (x.truncate N))
        m (fun j => (times j : ℝ)) (fun j => (times j).coe_nonneg) (fun _ _ hij => htimes hij)).1 a
    · exact le_rfl
  have he : {ω | ∀ j, observe hN ((HeightDualityBirthPath.realization ω (times j)).truncate N)=states j} =
      obs ⁻¹' S := by
    ext ω
    simp only [S,mem_preimage,mem_singleton_iff,mem_ofPred_eq,funext_iff,π,obs]
  rw [he,← Measure.map_apply hobs hS]
  calc
    _ = ∑' a, S.indicator (fun a => ((HeightDualityBirthPath.depthMeasure b x).map obs) {a}) a :=
      (Measure.tsum_indicator_apply_singleton _ S hS).symm
    _ = ∑' a, ENNReal.ofReal (if π a=states then
        DetStructures.fdd (LevelBirthArray.birth b) (DetStructures.delta (x.truncate N))
          (fun j => (times j : ℝ)) a else 0) := by
      apply tsum_congr
      intro a
      by_cases ha : π a=states <;> simp [S,ha,hd]
    _ = _ := by
      have hs := birth_fdd_lumping hN b (x.truncate N) times htimes states
      rw [← ENNReal.ofReal_tsum_of_nonneg hfiltered hs.summable,hs.tsum_eq]

def transition {K L D : ℕ} (b : ℕ → Rates) (s t : ℝ≥0) : State K L D → State K L D → ℝ :=
  birth b ((t-s : ℝ≥0) : ℝ)

theorem realization_observe_cylinder {K L D N : ℕ} (hN : K+L ≤ N) (b : ℕ → Rates)
    (x : InfiniteArray) (m : ℕ) (times : Fin (m+1) → ℝ≥0)
    (states : Fin (m+1) → State K L D) (htimes : Monotone times) :
    ((HeightDualityBirthPath.depthMeasure b x)
      {ω | ∀ j, observe hN ((HeightDualityBirthPath.realization ω (times j)).truncate N)=states j}).toReal =
      finiteHistoryWeight (transition b) (observe hN (x.truncate N)) times states := by
  rw [realization_observe_fdd hN b x m times states htimes]
  have hp := (DetStructures.MarkovFunctions.fdd_countingProbability (birth b) (birth_probability b)
    (DetStructures.delta_countingProbability (observe hN (x.truncate N))) m (fun j => (times j : ℝ))
    (fun j => (times j).coe_nonneg) (fun _ _ hij => htimes hij)).1 states
  rw [ENNReal.toReal_ofReal hp,fdd_eq_history (birth b) _ times htimes]
  rfl

end InhomogeneousModels.HeightDualityBirthWindow
