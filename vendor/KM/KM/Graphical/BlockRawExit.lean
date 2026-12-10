module

public import KM.Graphical.BlockRawProcesses

/-! The finite lifetime in Remark 2.12 is the first nonnegative exit of
the independent row from the source chamber. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace KM.Graphical.BlockRawPath

open BlockKernels AdmissibleKilledProcess UnboundedKilledPaths

/-- The first time the independent row is outside the chamber, infinite
when there is no such time. -/
def firstChamberExit (R : Rates) {n : ℕ} (f : PathSpace.Space (AdmissibleKilledProcess.Row n)) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | ¬ validConfig R (PathSpace.eval (t:ℝ) f)})

/-- Killing the row on the closed observation interval makes its cemetery
lifetime equal to the first chamber exit on each trajectory. -/
theorem lifetime_killedRow (R : Rates) {n : ℕ} (f : PathSpace.Space (AdmissibleKilledProcess.Row n)) :
    lifetime (PathSpace.pathMap (process R) (process_cadlag R) f) = firstChamberExit R f := by
  apply le_antisymm <;> apply le_sInf
  · rintro _ ⟨t, ht, rfl⟩
    apply sInf_le
    refine ⟨t, (process_eq_none_iff (t:ℝ) f).mpr ?_, rfl⟩
    exact fun h => ht (h t t.property (le_max_left _ _))
  · rintro _ ⟨t, ht, rfl⟩
    have hbad := (process_eq_none_iff (t:ℝ) f).mp ht
    simp only [survival, mem_ofPred_eq, not_forall] at hbad
    obtain ⟨s, hs, hst, hx⟩ := hbad
    let u : ℝ≥0 := ⟨s, hs⟩
    have hut : u ≤ t := by
      change s ≤ (t:ℝ)
      simpa only [max_eq_left (show 0 ≤ (t:ℝ) from t.property)] using hst
    have hlow : firstChamberExit R f ≤ (u:ℝ≥0∞) := sInf_le ⟨u, hx, rfl⟩
    exact hlow.trans (ENNReal.coe_le_coe.mpr hut)

/-- The first chamber exit is a random variable on evaluation path space. -/
theorem measurable_firstChamberExit (R : Rates) (n : ℕ) :
    Measurable (firstChamberExit R (n := n)) := by
  have h := measurable_lifetime.comp
    (PathSpace.measurable_pathMap (process R (n := n)) (process_cadlag R) (process_measurable R))
  convert h using 1
  funext f
  exact (lifetime_killedRow R f).symm

/-- The upward lifetime has the first-exit distribution of the independent
dual row on its source lattice. -/
theorem upPathLaw_firstChamberExit (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : UpState R n) :
    (upPathLaw R hA a).map lifetime =
      (AdmissibleIndependentPaths.cadlagPathLaw R true (chamberIntegers a.y)).map (firstChamberExit R) := by
  rw [upPathLaw_lifetime]
  change (cadlagLaw R true a.y).map lifetime = _
  rw [cadlagLaw, PathSpace.processLaw, Measure.map_map measurable_lifetime
    (PathSpace.measurable_pathMap (process R) (process_cadlag R) (process_measurable R))]
  exact congrArg (fun g => (AdmissibleIndependentPaths.cadlagPathLaw R true
    (chamberIntegers a.y)).map g) (funext (lifetime_killedRow R))

/-- The equal-size lifetime has the first-exit distribution of the independent
original row on its source lattice. -/
theorem samePathLaw_firstChamberExit (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : SameState R n) :
    (samePathLaw R hA a).map lifetime =
      (AdmissibleIndependentPaths.cadlagPathLaw R false (chamberIntegers a.y)).map (firstChamberExit R) := by
  rw [samePathLaw_lifetime]
  change (cadlagLaw R false a.y).map lifetime = _
  rw [cadlagLaw, PathSpace.processLaw, Measure.map_map measurable_lifetime
    (PathSpace.measurable_pathMap (process R) (process_cadlag R) (process_measurable R))]
  exact congrArg (fun g => (AdmissibleIndependentPaths.cadlagPathLaw R false
    (chamberIntegers a.y)).map g) (funext (lifetime_killedRow R))

end KM.Graphical.BlockRawPath
