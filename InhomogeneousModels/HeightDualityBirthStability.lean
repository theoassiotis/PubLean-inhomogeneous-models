module

public import InhomogeneousModels.HeightDualityBirthStabilityBound
public import InhomogeneousModels.HeightDualityBirthPathObservations
public import InhomogeneousModels.HeightDualityGraphicalSupport
public import InhomogeneousModels.ContinuousTopProcess

/-! Proposition 2.43, continuous branch, for the actual arbitrary-start
realization. The source uniform upper rate bound supplies the dominating
proposal rate; no independent-clock or graphical-coupling premise is assumed. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators NNReal ENNReal
namespace InhomogeneousModels.HeightDualityBirthStability
open HeightDuality HeightDualityBirthPath DetStructures.ArrayPath

def observation (N : ℕ) (t : ℝ≥0) (ω : TraceDepthTrajectory) : DetStructures.State N :=
  toDetState ((realization ω t).truncate N).val

theorem measurable_observation (N : ℕ) (t : ℝ≥0) : Measurable (observation N t) := by
  have h := (measurable_finite_eval N (t:ℝ)).comp measurable_toPath
  convert h using 1
  funext ω
  exact realization_toDetState ω t N

/-- The actual one-time finite-depth distribution on the realization space. -/
theorem observation_singleton (b : ℕ → Rates) (x : InfiniteArray) (N : ℕ) (t : ℝ≥0)
    (a : DetStructures.State N) :
    ((depthMeasure b x) {ω | observation N t ω = a}).toReal =
      LevelBirthArray.squareBirth b N t (initial x N) a := by
  have h := processMeasure_fdd b x N 0 (fun _ => t) monotone_const (fun _ => a)
  have hm : MeasurableSet {ω : Space |
      (fun _ : Fin 1 => DetStructures.restrict N (eval (t:ℝ) ω)) = (fun _ => a)} :=
    measurableSet_eq_fun (Measurable.of_eval (fun _ => measurable_finite_eval N (t:ℝ))) measurable_const
  rw [HeightDualityBirthPath.processMeasure,Measure.map_apply measurable_toPath hm] at h
  have he : toPath ⁻¹' {ω : Space |
      (fun _ : Fin 1 => DetStructures.restrict N (eval (t:ℝ) ω)) = (fun _ => a)} =
      {ω | observation N t ω = a} := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_ofPred_eq]
    rw [←realization_toDetState ω t N]
    exact ⟨fun hh => congrFun hh 0,fun hh => funext fun _ => hh⟩
  rw [he] at h
  have heq : DetStructures.fdd (LevelBirthArray.squareBirth b N) (DetStructures.delta (initial x N))
      (fun _ : Fin 1 => (t:ℝ)) (fun _ => a) = LevelBirthArray.squareBirth b N t (initial x N) a := by
    simp [DetStructures.Path.fdd_delta]
  rw [heq] at h
  rw [h,ENNReal.toReal_ofReal ((LevelBirthArray.squareBirth_countingProbability b N t t.coe_nonneg _).1 a)]

/-- Every finite-depth event has the genuine actual birth probability mass. -/
theorem observation_event (b : ℕ → Rates) (x : InfiniteArray) (N : ℕ) (t : ℝ≥0)
    (P : DetStructures.State N → Prop) :
    ((depthMeasure b x) {ω | P (observation N t ω)}).toReal =
      eventMass P (LevelBirthArray.squareBirth b N t (initial x N)) := by
  have h := real_measure_preimage_eq_tsum (depthMeasure b x) (measurable_observation N t) {a | P a}
  simp only [Set.preimage,Set.mem_singleton_iff,Set.mem_ofPred_eq] at h
  simp_rw [observation_singleton] at h
  exact h

/-- Square-storage observation of the physical particle on a selected diagonal. -/
theorem observation_diagonal {N m k r : ℕ} (hN : k+r+m ≤ N) (y : InfiniteArray) (j : Fin m) :
    toDetState (y.truncate N).val (diagonalTarget N m k r hN j).1 (diagonalTarget N m k r hN j).2 =
      k+columnValue y k (r+j.val) := by
  have hp := particle_eq_column_at y (k+r+j.val) ⟨k,by omega⟩
  change y.data (k+r+j.val) ⟨k,by omega⟩ = k+columnValue y k (k+r+j.val-k) at hp
  rw [show k+r+j.val-k = r+j.val by omega] at hp
  simpa only [toDetState,InfiniteArray.truncate,truncateRaw,diagonalTarget,
    show k < k+r+j.val+1 from by omega,dite_true] using hp

/-- The event of a wholly displaced infinite column has zero actual probability. -/
theorem displaced_column_measure_zero (b : ℕ → Rates) (x : StableArray)
    (R : ℝ) (hR : 0 ≤ R) (hb : ∀ n, (b n).upper ≤ R) (t : ℝ≥0) (k : ℕ) :
    (depthMeasure b x.val) {ω | ∀ s : ℕ, 0 < columnValue (realization ω t) k s} = 0 := by
  let μ := depthMeasure b x.val
  let bad : Set TraceDepthTrajectory := {ω | ∀ s : ℕ, 0 < columnValue (realization ω t) k s}
  obtain ⟨r,hr⟩ := (column x k).stable
  let p : ℝ := 1-Real.exp (-(R*(k+1))*(t:ℝ))
  have hp0 : 0 ≤ p := by
    apply sub_nonneg.mpr
    apply Real.exp_le_one_iff.mpr
    have hk : 0 ≤ R*(k+1) := mul_nonneg hR (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) t.coe_nonneg
  have hp1 : p < 1 := by dsimp [p]; linarith [Real.exp_pos (-(R*(k+1))*(t:ℝ))]
  have hbound (m : ℕ) : (μ bad).toReal ≤ p^m := by
    let N := k+r+m
    let target := diagonalTarget N m k r le_rfl
    let P : DetStructures.State N → Prop := fun a => ∀ j : Fin m, k < a (target j).1 (target j).2
    have hinit (j : Fin m) : initial x.val N (target j).1 (target j).2 = k := by
      have h := observation_diagonal (N := N) (m := m) (k := k) (r := r) le_rfl x.val j
      have hz := hr (r+j.val) (by omega)
      change columnValue x.val k (r+j.val) = 0 at hz
      change toDetState (x.val.truncate N).val (target j).1 (target j).2 = k
      rw [h,hz,Nat.add_zero]
    have hkernel := squareBirth_diagonal_bound (N := N) (m := m) (k := k) (r := r) le_rfl
      b R hR hb (initial x.val N) hinit (t:ℝ) t.coe_nonneg
    have hsubset : bad ⊆ {ω | P (observation N t ω)} := by
      intro ω hω j
      have hpos := hω (r+j.val)
      have h := observation_diagonal (N := N) (m := m) (k := k) (r := r) le_rfl (realization ω t) j
      change k < toDetState ((realization ω t).truncate N).val (target j).1 (target j).2
      rw [h]
      omega
    calc
      _ ≤ (μ {ω | P (observation N t ω)}).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsubset)
      _ = eventMass P (LevelBirthArray.squareBirth b N t (initial x.val N)) :=
        observation_event b x.val N t P
      _ ≤ p^m := hkernel
  have hzero : (μ bad).toReal = 0 := le_antisymm
    (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1) (Eventually.of_forall hbound)) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).1 hzero).resolve_right (measure_ne_top _ _)

/-- Proposition 2.43 at a fixed time, for the actual arbitrary stable start. -/
theorem realization_stable_ae (b : ℕ → Rates) (x : StableArray) (R : ℝ)
    (hR : 0 ≤ R) (hb : ∀ n, (b n).upper ≤ R) (t : ℝ≥0) :
    ∀ᵐ ω ∂depthMeasure b x.val, Stable (realization ω t) := by
  have hs : ∀ᵐ ω ∂depthMeasure b x.val, ∀ k : ℕ, ∃ s : ℕ, columnValue (realization ω t) k s = 0 := by
    rw [ae_all_iff]
    intro k
    rw [ae_iff]
    have h := displaced_column_measure_zero b x R hR hb t k
    simpa only [not_exists,Nat.pos_iff_ne_zero] using h
  filter_upwards [hs] with ω hω
  exact (stable_iff_column_zero (realization ω t)).2 hω

/-- Proposition 2.43, continuous pure-birth branch: simultaneous all-time IA*
stability under the actual arbitrary-start probability law and source bounded rates. -/
theorem realization_stable_all_times_ae (b : ℕ → Rates) (x : StableArray) (R : ℝ)
    (hR : 0 ≤ R) (hb : ∀ n, (b n).upper ≤ R) :
    ∀ᵐ ω ∂depthMeasure b x.val, ∀ t : ℝ≥0, Stable (realization ω t) := by
  apply stable_all_times_ae_of_cofinal (depthMeasure b x.val) realization (fun m : ℕ => (m:ℝ≥0))
  · intro t
    obtain ⟨m,hm⟩ := exists_nat_ge (t:ℝ)
    exact ⟨m,by exact_mod_cast hm⟩
  · exact realization_ae_monotone b x.val
  · intro m
    exact realization_stable_ae b x R hR hb m

end InhomogeneousModels.HeightDualityBirthStability
