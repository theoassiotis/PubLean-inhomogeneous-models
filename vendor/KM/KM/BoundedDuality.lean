module

public import KM.BoundedPaths
public import KM.DiscreteDuality

                                                                         
                                                                         
                                                                            
                                                                           
                   
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
namespace KM.BoundedDuality
open BoundedPaths

/-- The concrete original/dual Poisson semigroups satisfy Siegmund duality. -/
theorem kernel_siegmund (E : Environment) (t : ℝ) (ht : 0 ≤ t) (x y : State) :
    (∑' z, kernel E false t x z * siegmund z y) =
      ∑' z, kernel E true t y z * siegmund x z :=
  DiscreteDuality.poissonEvolution_duality
    (holding_countingProbability E false) (holding_countingProbability E true)
    siegmund_nonneg siegmund_le_one (holding_siegmund E) E.clock t
    (mul_nonneg E.clock_pos.le ht) x y

theorem kernel_countingProbability (E : Environment) (dual : Bool) (t : ℝ)
    (ht : 0 ≤ t) (x : State) : DetStructures.CountingProbability (kernel E dual t x) :=
  DetStructures.poissonEvolution_countingProbability (holding_countingProbability E dual)
    E.clock t (mul_nonneg E.clock_pos.le ht) x

/-- The actual one-time singleton probability, extracted from full FDDs. -/
theorem pathLaw_singleton (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (x y : State) :
    pathLaw E dual x {ω | process t ω = y} = ENNReal.ofReal (kernel E dual t x y) := by
  let times : Fin 1 → ℝ≥0 := fun _ => ⟨t, ht⟩
  have hcoe (j : Fin 1) : (times j : ℝ) = t := rfl
  have h := pathLaw_fdd E dual x (n := 0) times
    (fun _ _ _ => le_rfl) (fun _ => y)
  simp only [hcoe, DetStructures.Path.fdd_delta, Fin.prod_univ_zero, mul_one] at h
  simpa [funext_iff] using h

/-- The marginal distribution is the honest PMF with the proved Poisson row. -/
theorem pathLaw_marginal (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (x : State) :
    (pathLaw E dual x).map (process t) =
      (DetStructures.Path.rowPMF (kernel E dual t)
        (kernel_countingProbability E dual t ht) x).toMeasure := by
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply (process_measurable t) (measurableSet_singleton y)]
  change pathLaw E dual x {ω | process t ω = y} = _
  rw [pathLaw_singleton E dual t ht]
  rw [PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y)]
  rfl

/-- Every endpoint event has the literal indicator-weighted Poisson mass. -/
theorem pathLaw_event (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (x : State) (A : Set State) :
    pathLaw E dual x {ω | process t ω ∈ A} =
      ENNReal.ofReal (∑' z, kernel E dual t x z * if z ∈ A then 1 else 0) := by
  have hA : MeasurableSet A := Set.to_countable A |>.measurableSet
  change pathLaw E dual x ((process t) ⁻¹' A) = _
  rw [← Measure.map_apply (process_measurable t) hA, pathLaw_marginal E dual t ht,
    PMF.toMeasure_apply _ hA]
  rw [DiscreteDuality.ofReal_weighted_tsum (kernel_countingProbability E dual t ht x)
    (fun z => by split_ifs <;> norm_num) (fun z => by split_ifs <;> norm_num)]
  apply tsum_congr
  intro z
  by_cases hz : z ∈ A
  · simp only [Set.indicator_of_mem hz, ite_eq_left hz, ENNReal.ofReal_one, mul_one]
    rfl
  · simp [hz]

/-- Lower live tail. The original process has no cemetery mass. -/
def LowerEvent (t : ℝ) (y : ℕ) : Set Sample :=
  {ω | ∃ n : ℕ, process t ω = some n ∧ n ≤ y}

/-- Upper live tail of the killed dual. A dead dual is excluded. -/
def UpperEvent (t : ℝ) (x : ℕ) : Set Sample :=
  {ω | ∃ m : ℕ, process t ω = some m ∧ x ≤ m}

/-- Exact probability version of bounded half-line Siegmund duality:
`P(X_t ≤ y) = P(dualY_t is live and ≥ x)`. -/
theorem pathLaw_lower_eq_dual_upper (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (x y : ℕ) :
    pathLaw E false (some x) (LowerEvent t y) =
      pathLaw E true (some y) (UpperEvent t x) := by
  let A : Set State := {z | z = none ∨ ∃ n : ℕ, z = some n ∧ n ≤ y}
  let B : Set State := {z | ∃ m : ℕ, z = some m ∧ x ≤ m}
  have hA : LowerEvent t y =ᵐ[pathLaw E false (some x)] {ω | process t ω ∈ A} := by
    filter_upwards [pathLaw_original_ae_live E x] with ω hω
    simp only [LowerEvent, Set.mem_ofPred_eq, A]
    exact propext (or_iff_right (hω t)).symm
  rw [measure_congr hA, pathLaw_event E false t ht (some x) A]
  change _ = pathLaw E true (some y) {ω | process t ω ∈ B}
  rw [pathLaw_event E true t ht (some y) B]
  have h := kernel_siegmund E t ht (some x) (some y)
  apply congrArg ENNReal.ofReal
  trans ∑' z, kernel E false t (some x) z * siegmund z (some y)
  · apply tsum_congr
    intro z
    cases z <;> simp [A, siegmund]
  rw [h]
  apply tsum_congr
  intro z
  cases z <;> simp [B, siegmund]

theorem measurableSet_lowerEvent (t : ℝ) (y : ℕ) : MeasurableSet (LowerEvent t y) :=
  (process_measurable t) (Set.to_countable {z : State | ∃ n : ℕ, z = some n ∧ n ≤ y}
    |>.measurableSet)

theorem measurableSet_upperEvent (t : ℝ) (x : ℕ) : MeasurableSet (UpperEvent t x) :=
  (process_measurable t) (Set.to_countable {z : State | ∃ m : ℕ, z = some m ∧ x ≤ m}
    |>.measurableSet)

/-- Original strict upper tail. -/
def StrictUpperEvent (t : ℝ) (y : ℕ) : Set Sample :=
  {ω | ∃ n : ℕ, process t ω = some n ∧ y < n}

/-- The dual complement includes its cemetery mass. -/
def DeadOrLowerEvent (t : ℝ) (x : ℕ) : Set Sample :=
  {ω | process t ω = none ∨ ∃ m : ℕ, process t ω = some m ∧ m < x}

/-- The complementary identity is exactly where the dead dual is included:
`P(X_t > y) = P(dualY_t dead OR live < x)`. -/
theorem pathLaw_strictUpper_eq_dual_deadOrLower (E : Environment)
    (t : ℝ) (ht : 0 ≤ t) (x y : ℕ) :
    pathLaw E false (some x) (StrictUpperEvent t y) =
      pathLaw E true (some y) (DeadOrLowerEvent t x) := by
  have hA : StrictUpperEvent t y =ᵐ[pathLaw E false (some x)] (LowerEvent t y)ᶜ := by
    filter_upwards [pathLaw_original_ae_live E x] with ω hω
    cases hz : process t ω with
    | none => exact False.elim (hω t hz)
    | some n => simp [StrictUpperEvent, LowerEvent, hz, not_le]
  have hB : DeadOrLowerEvent t x = (UpperEvent t x)ᶜ := by
    ext ω
    cases hz : process t ω <;> simp [DeadOrLowerEvent, UpperEvent, hz, not_le]
  rw [measure_congr hA, hB,
    measure_compl (measurableSet_lowerEvent t y) (measure_ne_top _ _),
    measure_compl (measurableSet_upperEvent t x) (measure_ne_top _ _),
    measure_univ, measure_univ, pathLaw_lower_eq_dual_upper E t ht x y]

/-- Upper live endpoint together with survival at every real time in [0,t]. -/
def SurvivingUpperEvent (t : ℝ) (x : ℕ) : Set Sample :=
  {ω | (∃ m : ℕ, process t ω = some m ∧ x ≤ m) ∧
    ∀ s : ℝ, 0 ≤ s → s ≤ t → process s ω ≠ none}

/-- Endpoint liveness of an absorbing path implies survival at every prior
real time, simultaneously; no rational-only survival replacement is used. -/
theorem upperEvent_ae_surviving (E : Environment) (dual : Bool) (start : State)
    (t : ℝ) (x : ℕ) :
    UpperEvent t x =ᵐ[pathLaw E dual start] SurvivingUpperEvent t x := by
  filter_upwards [pathLaw_ae_absorbing E dual start] with ω hω
  apply propext
  constructor
  · rintro ⟨m, hm, hxm⟩
    refine ⟨⟨m, hm, hxm⟩, ?_⟩
    intro s hs hst hdead
    have htdead := hω s t hs hst hdead
    rw [hm] at htdead
    simp at htdead
  · exact And.left

/-- The killed-survival upper-tail formulation of the actual bounded paths. -/
theorem pathLaw_lower_eq_dual_survivingUpper (E : Environment)
    (t : ℝ) (ht : 0 ≤ t) (x y : ℕ) :
    pathLaw E false (some x) (LowerEvent t y) =
      pathLaw E true (some y) (SurvivingUpperEvent t x) := by
  rw [pathLaw_lower_eq_dual_upper E t ht x y]
  exact measure_congr (upperEvent_ae_surviving E true (some y) t x)

#print axioms kernel_siegmund
#print axioms pathLaw_marginal
#print axioms pathLaw_lower_eq_dual_upper
#print axioms pathLaw_strictUpper_eq_dual_deadOrLower
#print axioms pathLaw_lower_eq_dual_survivingUpper
end KM.BoundedDuality
