module

public import InhomogeneousModels.LevelBirthArrayPathFinite

/-! Whole rational-track consistency of the actual level-dependent clocks.
The contraction is performed at every observation interval before taking the
countable path-space extension. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
namespace InhomogeneousModels.LevelBirthArrayPath
open LevelBirthArray DetStructures.ArrayPath

/-- Exact forward lumping of every real-time history, from every finite depth. -/
theorem sampleMeasure_projected_fdd (b : ℕ → Rates) {M N : ℕ} (hMN : M≤N)
    {m : ℕ} (times : Fin (m+1) → ℝ≥0) (htimes : Monotone times)
    (states : Fin (m+1) → DetStructures.State M) :
    sampleMeasure b N {ω | (fun j => DetStructures.project M (DetStructures.Path.timeState (times j) ω))=states} =
      sampleMeasure b M {ω | (fun j => DetStructures.Path.timeState (times j) ω)=states} := by
  let obs : DetStructures.Path.Sample (DetStructures.State N) → (Fin (m+1) → DetStructures.State N) :=
    fun ω j => DetStructures.Path.timeState (times j) ω
  have hobs : Measurable obs := Measurable.of_eval fun _ => DetStructures.Path.measurable_timeState _
  let π : (Fin (m+1) → DetStructures.State N) → (Fin (m+1) → DetStructures.State M) :=
    fun a j => DetStructures.project M (a j)
  have hπ : Measurable π := measurable_of_countable _
  let S : Set (Fin (m+1) → DetStructures.State N) := π ⁻¹' {states}
  have hS : MeasurableSet S := hπ (measurableSet_singleton states)
  have hlump (t : ℝ) (ht : 0≤t) (x : DetStructures.State N) (y : DetStructures.State M) :
      HasSum (fun z => if DetStructures.project M z=y then squareBirth b N t x z else 0)
        (squareBirth b M t (DetStructures.project M x) y) := by
    have hp := squareBirth_countingProbability b N t ht x
    have hs : Summable (fun z => if DetStructures.project M z=y then squareBirth b N t x z else 0) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> first | exact hp.1 _ | exact le_rfl)
        (fun _ => by split_ifs <;> first | exact le_rfl | exact hp.1 _) hp.2.1
    convert hs.hasSum using 1
    rw [← squareBirth_projection hMN b t ht x y]
    unfold DetStructures.countingPushforward
    apply tsum_congr
    intro z
    by_cases hz : DetStructures.project M z=y <;> simp [hz]
  have hs := DetStructures.MarkovFunctions.fdd_projection_lumping_hasSum (DetStructures.project M)
    (squareBirth b N) (squareBirth b M) (squareBirth_countingProbability b N)
    (squareBirth_countingProbability b M) (fun t ht x y => by
      convert hlump t ht x y using 1
      funext z
      by_cases hz : DetStructures.project M z=y <;> simp [hz]) (DetStructures.delta_countingProbability (DetStructures.packed N))
    m (fun j => (times j : ℝ)) (fun j => (times j).coe_nonneg) (fun _ _ hij => htimes hij) states
  have hd (a : Fin (m+1) → DetStructures.State N) :
      ((sampleMeasure b N).map obs) {a} =
        ENNReal.ofReal (DetStructures.fdd (squareBirth b N) (DetStructures.delta (DetStructures.packed N))
          (fun j => (times j : ℝ)) a) := by
    rw [Measure.map_apply hobs (measurableSet_singleton a)]
    exact sampleMeasure_fdd b N times htimes a
  have hfiltered (a : Fin (m+1) → DetStructures.State N) :
      0 ≤ if π a=states then DetStructures.fdd (squareBirth b N) (DetStructures.delta (DetStructures.packed N))
        (fun j => (times j : ℝ)) a else 0 := by
    split_ifs
    · exact (DetStructures.MarkovFunctions.fdd_countingProbability (squareBirth b N)
        (squareBirth_countingProbability b N) (DetStructures.delta_countingProbability (DetStructures.packed N))
        m (fun j => (times j : ℝ)) (fun j => (times j).coe_nonneg) (fun _ _ hij => htimes hij)).1 a
    · exact le_rfl
  calc
    _ = ((sampleMeasure b N).map obs) S := by rw [Measure.map_apply hobs hS]; rfl
    _ = ∑' a, S.indicator (fun a => ((sampleMeasure b N).map obs) {a}) a :=
      (Measure.tsum_indicator_apply_singleton _ S hS).symm
    _ = ∑' a, ENNReal.ofReal (if π a=states then
        DetStructures.fdd (squareBirth b N) (DetStructures.delta (DetStructures.packed N))
          (fun j => (times j : ℝ)) a else 0) := by
      apply tsum_congr
      intro a
      by_cases ha : π a=states <;> simp [S,ha,hd]
    _ = ENNReal.ofReal (DetStructures.fdd (squareBirth b M)
        (DetStructures.countingPushforward (DetStructures.project M) (DetStructures.delta (DetStructures.packed N)))
          (fun j => (times j : ℝ)) states) := by
      have hs' : HasSum (fun a : Fin (m+1) → DetStructures.State N =>
          if π a=states then DetStructures.fdd (squareBirth b N) (DetStructures.delta (DetStructures.packed N))
            (fun j => (times j : ℝ)) a else 0)
          (DetStructures.fdd (squareBirth b M)
            (DetStructures.countingPushforward (DetStructures.project M) (DetStructures.delta (DetStructures.packed N)))
            (fun j => (times j : ℝ)) states) := by
        convert hs using 1
        funext a
        by_cases hh : π a=states <;> simp [π] at hh ⊢
      rw [← ENNReal.ofReal_tsum_of_nonneg hfiltered hs'.summable,hs'.tsum_eq]
    _ = _ := by
      rw [sampleMeasure_fdd b M times htimes]
      congr 2
      funext y
      rw [DetStructures.countingPushforward_delta]
      congr 1
      funext n i
      have hn : n.val<N := n.isLt.trans_le hMN
      have hi : i.val<N := i.isLt.trans_le hMN
      simp [DetStructures.project,DetStructures.entry,DetStructures.packed,hn,hi]

/-- Projection of the entire actual rational trace law. Negative observations
are the constant extension of the packed initial state. -/
theorem traceMeasure_project (b : ℕ → Rates) {M N : ℕ} (hMN : M≤N) :
    (traceMeasure b N).map (traceProject M) = traceMeasure b M := by
  apply traceMeasure_ext
  intro m times htimes states
  let clipped : Fin (m+1) → ℝ≥0 := fun j => ⟨max (times j : ℝ) 0,le_max_right _ _⟩
  have hclipped : Monotone clipped := by
    intro i j hij
    exact max_le_max (by exact_mod_cast htimes hij) le_rfl
  have hobs : Measurable (fun v : Trace M => fun j => v (times j)) :=
    Measurable.of_eval fun j => measurable_pi_apply _
  have hB : MeasurableSet {v : Trace M | (fun j => v (times j))=states} := hobs (measurableSet_singleton states)
  rw [Measure.map_apply (measurable_traceProject M) hB]
  have hpre : MeasurableSet ((traceProject M : Trace N → Trace M) ⁻¹'
      {v : Trace M | (fun j => v (times j))=states}) := (measurable_traceProject M) hB
  rw [traceMeasure,traceMeasure,Measure.map_apply (measurable_traceOfSample N) hpre,
    Measure.map_apply (measurable_traceOfSample M) hB]
  have hN : traceOfSample ⁻¹' (traceProject M ⁻¹' {v : Trace M | (fun j => v (times j))=states}) =
      {ω : DetStructures.Path.Sample (DetStructures.State N) |
        (fun j => DetStructures.project M (DetStructures.Path.timeState (clipped j) ω))=states} := by
    ext ω
    change ((fun j => DetStructures.project M (DetStructures.Path.timeState (times j) ω))=states ↔
      (fun j => DetStructures.project M (DetStructures.Path.timeState (max (times j : ℝ) 0) ω))=states)
    simp only [timeState_max_zero]
  have hM : traceOfSample ⁻¹' {v : Trace M | (fun j => v (times j))=states} =
      {ω : DetStructures.Path.Sample (DetStructures.State M) |
        (fun j => DetStructures.Path.timeState (clipped j) ω)=states} := by
    ext ω
    change ((fun j => DetStructures.Path.timeState (times j) ω)=states ↔
      (fun j => DetStructures.Path.timeState (max (times j : ℝ) 0) ω)=states)
    simp only [timeState_max_zero]
  rw [hN,hM]
  exact sampleMeasure_projected_fdd b hMN clipped hclipped states

end InhomogeneousModels.LevelBirthArrayPath
