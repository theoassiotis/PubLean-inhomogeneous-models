module

public import DetStructures.Path.Continuous.FDD
public import DetStructures.Path.BirthGeometry
public import DetStructures.Uniformization.Admissibility
public import DetStructures.Uniformization.FiniteTruncation

/-! Actual finite-depth push-block paths for arbitrary initial probability masses. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators NNReal Topology
namespace DetStructures.ArrayPath

abbrev Trace (N : ℕ) := ℚ → State N

/-- Independent exponential clock and push-block skeleton, mixed over the initial law. -/
def finiteSampleMeasure (E : Environment) (N : ℕ) (ρ : PMF (State N)) :
    Measure (Path.Sample (State N)) :=
  Measure.sum (fun a => ρ a • Path.pathMeasure (clockBound E N) (discreteStep E N)
    (discreteStep_countingProbability E N) a)

/-- Rational observations of the actual right-continuous interpolation. -/
def traceOfSample {N : ℕ} (ω : Path.Sample (State N)) : Trace N :=
  fun q => Path.timeState (q : ℝ) ω

theorem measurable_traceOfSample (N : ℕ) : Measurable (@traceOfSample N) :=
  Measurable.of_eval (fun q => Path.measurable_timeState (q : ℝ))

/-- The finite-depth rational path law used for the projective construction. -/
def finiteTraceMeasure (E : Environment) (N : ℕ) (ρ : PMF (State N)) :
    Measure (Trace N) :=
  (finiteSampleMeasure E N ρ).map traceOfSample

instance finiteSampleMeasure_probability (E : Environment) (N : ℕ) (ρ : PMF (State N)) :
    IsProbabilityMeasure (finiteSampleMeasure E N ρ) := by
  constructor
  rw [finiteSampleMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have h (a : State N) : Path.pathMeasure (clockBound E N) (discreteStep E N)
      (discreteStep_countingProbability E N) a Set.univ = 1 := by
    letI := Path.pathMeasure_probability (clockBound_pos E N) (discreteStep E N)
      (discreteStep_countingProbability E N) a
    exact measure_univ
  simp_rw [Measure.smul_apply, smul_eq_mul, h, mul_one]
  exact ρ.tsum_coe

instance finiteTraceMeasure_probability (E : Environment) (N : ℕ) (ρ : PMF (State N)) :
    IsProbabilityMeasure (finiteTraceMeasure E N ρ) :=
  inferInstanceAs (IsProbabilityMeasure ((finiteSampleMeasure E N ρ).map traceOfSample))

theorem sample_cadlag {N : ℕ} (ω : Path.Sample (State N)) :
    IsCadlag (fun t : ℝ => Path.timeState t ω) :=
  Path.timeState_isCadlag ω

/-- Evaluation of the mixture, with no measurability restriction on the set. -/
theorem finiteSampleMeasure_apply (E : Environment) (N : ℕ) (ρ : PMF (State N))
    (S : Set (Path.Sample (State N))) :
    finiteSampleMeasure E N ρ S = ∑' a, ρ a *
      Path.pathMeasure (clockBound E N) (discreteStep E N)
        (discreteStep_countingProbability E N) a S := by
  simp only [finiteSampleMeasure, Measure.sum_apply_of_countable,
    Measure.smul_apply, smul_eq_mul]

/-- Any supported-initial-state almost-sure property transfers to the actual mixture. -/
theorem finiteSampleMeasure_ae (E : Environment) (N : ℕ) (ρ : PMF (State N))
    (P : Path.Sample (State N) → Prop)
    (h : ∀ a, ρ a ≠ 0 → ∀ᵐ ω ∂Path.pathMeasure (clockBound E N) (discreteStep E N)
      (discreteStep_countingProbability E N) a, P ω) :
    ∀ᵐ ω ∂finiteSampleMeasure E N ρ, P ω := by
  rw [finiteSampleMeasure, Measure.ae_sum_iff]
  intro a
  by_cases ha : ρ a = 0
  · simp [ha]
  · exact Measure.ae_smul_measure (h a ha) _

/-- The complete actual finite-dimensional law, for every initial PMF.
The first observation may be positive, and observation times may repeat. -/
theorem finiteSampleMeasure_fdd (E : Environment) (N : ℕ) (ρ : PMF (State N))
    {n : ℕ} (times : Fin (n+1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (n+1) → State N) :
    finiteSampleMeasure E N ρ {ω | (fun j => Path.timeState (times j) ω) = a} =
      ENNReal.ofReal (fdd (pushBlock E N) (fun x => (ρ x).toReal)
        (fun j => (times j : ℝ)) a) := by
  have hfirst (x : State N) : 0 ≤ pushBlock E N (times 0) x (a 0) :=
    (pushBlock_countingProbability E N _ (times 0).coe_nonneg x).1 _
  have hprod : 0 ≤ ∏ j : Fin n,
      pushBlock E N ((times j.succ : ℝ) - times j.castSucc) (a j.castSucc) (a j.succ) :=
    Finset.prod_nonneg fun j _ =>
      (pushBlock_countingProbability E N _ (sub_nonneg.mpr (hmono j.castSucc_le_succ)) _).1 _
  have hs : Summable (fun x => (ρ x).toReal * pushBlock E N (times 0) x (a 0)) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (hfirst x))
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (countingProbability_le_one
          (pushBlock_countingProbability E N _ (times 0).coe_nonneg x) _))
      (ENNReal.summable_toReal ρ.tsum_coe_ne_top)
  rw [finiteSampleMeasure_apply]
  simp_rw [Path.pathMeasure_fdd (clockBound_pos E N) (discreteStep E N)
    (discreteStep_countingProbability E N) _ times hmono a, Path.fdd_delta]
  change (∑' x, ρ x * ENNReal.ofReal
    (pushBlock E N (times 0) x (a 0) *
      ∏ j : Fin n, pushBlock E N ((times j.succ : ℝ) - times j.castSucc)
        (a j.castSucc) (a j.succ))) = _
  simp_rw [ENNReal.ofReal_mul (hfirst _), ← mul_assoc]
  rw [ENNReal.tsum_mul_right]
  have hsum : (∑' x, ρ x * ENNReal.ofReal (pushBlock E N (times 0) x (a 0))) =
      ENNReal.ofReal (∑' x, (ρ x).toReal * pushBlock E N (times 0) x (a 0)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun x => mul_nonneg ENNReal.toReal_nonneg (hfirst x)) hs]
    apply tsum_congr
    intro x
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ρ.apply_ne_top x)]
  rw [hsum, fdd, ENNReal.ofReal_mul
    (tsum_nonneg fun x => mul_nonneg ENNReal.toReal_nonneg (hfirst x))]

theorem timeState_nonpositive {α : Type*} (ω : Path.Sample α) {t : ℝ} (ht : t ≤ 0) :
    Path.timeState t ω = ω.2 0 := by
  by_cases hG : Path.Clock.GoodClock ω.1
  · simp only [Path.timeState, ite_eq_left hG, Path.Clock.count_nonpositive hG ht]
  · simp [Path.timeState, hG]

theorem timeState_max_zero {α : Type*} (ω : Path.Sample α) (t : ℝ) :
    Path.timeState (max t 0) ω = Path.timeState t ω := by
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht]
  · rw [max_eq_right (le_of_not_ge ht), Path.timeState_zero,
      timeState_nonpositive ω (le_of_not_ge ht)]

/-- Actual skeleton properties can be pulled to the independent clock product. -/
theorem pathMeasure_ae_skeleton (E : Environment) (N : ℕ) (x : State N)
    (P : (ℕ → State N) → Prop)
    (hP : ∀ᵐ Z ∂Path.trajectoryMeasure (discreteStep E N)
      (discreteStep_countingProbability E N) x, P Z) :
    ∀ᵐ ω ∂Path.pathMeasure (clockBound E N) (discreteStep E N)
      (discreteStep_countingProbability E N) x, P ω.2 := by
  have hmap : (Path.pathMeasure (clockBound E N) (discreteStep E N)
      (discreteStep_countingProbability E N) x).map Prod.snd =
        Path.trajectoryMeasure (discreteStep E N) (discreteStep_countingProbability E N) x := by
    letI := Path.Clock.clockMeasure_probability (clockBound_pos E N)
    rw [Path.pathMeasure, Measure.map_snd_prod, measure_univ, one_smul]
  apply ae_of_ae_map measurable_snd.aemeasurable
  rw [hmap]
  exact hP

theorem trajectoryMeasure_ae_initial (E : Environment) (N : ℕ) (x : State N) :
    ∀ᵐ Z ∂Path.trajectoryMeasure (discreteStep E N)
      (discreteStep_countingProbability E N) x, Z 0 = x := by
  have h : ∀ᵐ a ∂(Path.trajectoryMeasure (discreteStep E N)
      (discreteStep_countingProbability E N) x).map (fun Z => Z 0), a = x := by
    rw [Path.trajectoryMeasure_initial]
    simp
  exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h

/-- Every actual embedded transition weakly increases all array entries. -/
theorem finiteSampleMeasure_ae_monotone_skeleton (E : Environment) (N : ℕ)
    (ρ : PMF (State N)) :
    ∀ᵐ ω ∂finiteSampleMeasure E N ρ, Monotone ω.2 := by
  apply finiteSampleMeasure_ae E N ρ
  intro x _
  apply pathMeasure_ae_skeleton E N x
  filter_upwards [Path.trajectoryMeasure_ae_transitions (discreteStep E N)
    (discreteStep_countingProbability E N) x] with Z hZ
  apply monotone_nat_of_le_succ
  intro k
  by_contra hle
  exact hZ k (discreteStep_eq_zero_of_not_le E N _ _ hle)

/-- Almost surely the constructed finite array is coordinatewise nondecreasing
at every real time, including its constant extension before zero. -/
theorem finiteSampleMeasure_ae_monotone (E : Environment) (N : ℕ) (ρ : PMF (State N)) :
    ∀ᵐ ω ∂finiteSampleMeasure E N ρ, Monotone (fun t : ℝ => Path.timeState t ω) := by
  filter_upwards [finiteSampleMeasure_ae_monotone_skeleton E N ρ] with ω hω
  intro s t hst
  by_cases hG : Path.Clock.GoodClock ω.1
  · simp only [Path.timeState, ite_eq_left hG]
    apply hω
    by_cases hs : 0 ≤ s
    · exact Path.Clock.count_mono hG hs hst
    · rw [Path.Clock.count_nonpositive hG (le_of_not_ge hs)]
      exact Nat.zero_le _
  · simp [Path.timeState, hG]

/-- An initial PMF is supported on genuine interlacing arrays. -/
def SupportedAdmissible {N : ℕ} (ρ : PMF (State N)) : Prop :=
  ∀ a, ρ a ≠ 0 → Admissible a

theorem finiteSampleMeasure_ae_admissible (E : Environment) (N : ℕ) (ρ : PMF (State N))
    (hρ : SupportedAdmissible ρ) :
    ∀ᵐ ω ∂finiteSampleMeasure E N ρ, ∀ t : ℝ, Admissible (Path.timeState t ω) := by
  apply finiteSampleMeasure_ae E N ρ
  intro x hx
  have hZ : ∀ᵐ Z ∂Path.trajectoryMeasure (discreteStep E N)
      (discreteStep_countingProbability E N) x, ∀ k, Admissible (Z k) := by
    filter_upwards [trajectoryMeasure_ae_initial E N x,
      Path.trajectoryMeasure_ae_transitions (discreteStep E N)
        (discreteStep_countingProbability E N) x] with Z hzero hstep k
    induction k with
    | zero => rw [hzero]; exact hρ x hx
    | succ k ih =>
      by_contra hbad
      exact hstep k (discreteStep_eq_zero_of_not_admissible E N _ _ ih hbad)
  filter_upwards [pathMeasure_ae_skeleton E N x _ hZ] with ω hω t
  unfold Path.timeState
  split_ifs <;> apply hω

/-- A direct right plateau for every rational observation of the actual path. -/
theorem traceOfSample_right_plateau {N : ℕ} (ω : Path.Sample (State N)) (q : ℚ) :
    ∃ r : ℚ, q < r ∧ traceOfSample ω r = traceOfSample ω q := by
  by_cases hG : Path.Clock.GoodClock ω.1
  · let S := Path.Clock.epoch ω.1
    have hex : ∀ t : ℝ, ∃ n, t < S (n+1) := Path.Clock.exists_crossing hG
    have ht := Path.epochCount_lt_next S (q : ℝ) (hex q)
    obtain ⟨r, hqr, hr⟩ := exists_rat_btwn ht
    refine ⟨r, by exact_mod_cast hqr, ?_⟩
    simp only [traceOfSample, Path.timeState_eq_interpolate ω hG,
      Path.interpolate]
    exact congrArg ω.2 (Path.epochCount_eq_right S (hex q) hqr.le hr)
  · refine ⟨q+1, by linarith, ?_⟩
    simp [traceOfSample, Path.timeState, hG]

theorem finiteTraceMeasure_ae (E : Environment) (N : ℕ) (ρ : PMF (State N))
    (P : Trace N → Prop) (hP : MeasurableSet {v | P v})
    (h : ∀ᵐ ω ∂finiteSampleMeasure E N ρ, P (traceOfSample ω)) :
    ∀ᵐ v ∂finiteTraceMeasure E N ρ, P v := by
  exact (ae_map_iff (measurable_traceOfSample N).aemeasurable hP).mpr h

theorem finiteTraceMeasure_ae_monotone (E : Environment) (N : ℕ) (ρ : PMF (State N)) :
    ∀ᵐ v ∂finiteTraceMeasure E N ρ, Monotone v := by
  apply finiteTraceMeasure_ae E N ρ
  · simp only [Monotone, Pi.le_def, Set.ofPred_forall]
    measurability
  · filter_upwards [finiteSampleMeasure_ae_monotone E N ρ] with ω hω
    intro q r hqr
    exact hω (by exact_mod_cast hqr)

theorem finiteTraceMeasure_ae_admissible (E : Environment) (N : ℕ) (ρ : PMF (State N))
    (hρ : SupportedAdmissible ρ) :
    ∀ᵐ v ∂finiteTraceMeasure E N ρ, ∀ q, Admissible (v q) := by
  apply finiteTraceMeasure_ae E N ρ
  · simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro q
    exact (measurable_pi_apply q : Measurable (fun v : Trace N => v q))
      (Set.to_countable {a : State N | Admissible a} |>.measurableSet)
  · filter_upwards [finiteSampleMeasure_ae_admissible E N ρ hρ] with ω hω q
    exact hω q

theorem finiteTraceMeasure_ae_nonpositive (E : Environment) (N : ℕ) (ρ : PMF (State N)) :
    ∀ᵐ v ∂finiteTraceMeasure E N ρ, ∀ q : ℚ, q ≤ 0 → v q = v 0 := by
  apply finiteTraceMeasure_ae E N ρ
  · simp only [Set.ofPred_forall]
    measurability
  · exact ae_of_all _ fun ω q hq => by
      change Path.timeState (q : ℝ) ω = Path.timeState ((0 : ℚ) : ℝ) ω
      rw [timeState_nonpositive ω (by exact_mod_cast hq)]
      simpa only [Rat.cast_zero] using (Path.timeState_zero ω).symm

theorem finiteTraceMeasure_ae_right_plateau (E : Environment) (N : ℕ) (ρ : PMF (State N)) :
    ∀ᵐ v ∂finiteTraceMeasure E N ρ, ∀ q : ℚ, ∃ r : ℚ, q < r ∧ v r = v q := by
  apply finiteTraceMeasure_ae E N ρ
  · simp only [Set.ofPred_forall, Set.ofPred_exists]
    measurability
  · exact ae_of_all _ fun ω => traceOfSample_right_plateau ω

/-- Rational-time version of the genuine finite-dimensional path law. -/
theorem finiteTraceMeasure_fdd (E : Environment) (N : ℕ) (ρ : PMF (State N))
    {n : ℕ} (times : Fin (n+1) → ℚ) (hnonneg : ∀ j, 0 ≤ times j)
    (hmono : Monotone times) (a : Fin (n+1) → State N) :
    finiteTraceMeasure E N ρ {v | (fun j => v (times j)) = a} =
      ENNReal.ofReal (fdd (pushBlock E N) (fun x => (ρ x).toReal)
        (fun j => (times j : ℝ)) a) := by
  rw [finiteTraceMeasure, Measure.map_apply (measurable_traceOfSample N)
    (measurableSet_eq_fun (by fun_prop) measurable_const)]
  exact finiteSampleMeasure_fdd E N ρ
    (fun j => ⟨(times j : ℝ), by exact_mod_cast hnonneg j⟩)
    (fun i j hij => show (times i : ℝ) ≤ (times j : ℝ) by exact_mod_cast hmono hij) a

end DetStructures.ArrayPath
