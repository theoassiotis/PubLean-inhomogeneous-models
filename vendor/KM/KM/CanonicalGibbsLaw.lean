module

public import KM.BoundedSpectralMeasure
public import KM.PackedSpectralLaw
public import KM.GibbsState

                                                                          
                                                                      
                                                                             
                                                                           
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace KM.CanonicalGibbsLaw

/-- An actual packed Doob row, written with its constructed spectral density. -/
def top (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    PMF (Chamber E.rates.lattice (n + 1)) :=
  PackedSpectralLaw.spectralPMF E dual (BoundedSpectralMeasure.active_specification E dual)
    (BoundedSpectralMeasure.isCompact_support_activeMeasure E dual) n t ht

theorem top_apply (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (y : Chamber E.rates.lattice (n + 1)) :
    top E dual n t ht y = ENNReal.ofReal
      (PackedSpectralLaw.kernel E dual n t (PackedSpectralLaw.packed E (n + 1)) y) := by
  rw [top, PackedSpectralLaw.spectralPMF_apply,
    ← PackedSpectralLaw.packed_kernel_eq_spectralRow E dual
      (BoundedSpectralMeasure.active_specification E dual)
      (BoundedSpectralMeasure.isCompact_support_activeMeasure E dual) n t ht]

theorem top_zero (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ) :
    top E dual n 0 le_rfl = PMF.pure (PackedSpectralLaw.packed E (n + 1)) := by
  classical
  apply PMF.ext
  intro y
  rw [top_apply, PackedSpectralLaw.kernel_zero]
  by_cases hy : y = PackedSpectralLaw.packed E (n + 1)
  · subst y
    simp [DetStructures.delta, PMF.pure_apply]
  · simp [DetStructures.delta, PMF.pure_apply, hy, Ne.symm hy]

def original (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    PMF (State (2 * n + 1)) :=
  GibbsState.originalStateLaw E.positive E.halfLine n (top E false n t ht)

def dual (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    PMF (State (2 * n + 2)) :=
  GibbsState.dualStateLaw E.positive E.halfLine n (top E true n t ht)

theorem original_apply (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (p : GibbsTower.OriginalTower E.rates n) :
    original E n t ht (GibbsState.originalState E.rates E.halfLine n p) =
      ENNReal.ofReal (PackedSpectralLaw.spectralRow E false
        (BoundedSpectralMeasure.measure E) n t (GibbsTower.originalTop E.rates n p)) *
      GibbsTower.originalWeight E.rates E.halfLine n p := by
  exact GibbsState.originalStateLaw_apply E.positive E.halfLine n _ p

theorem dual_apply (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (p : GibbsTower.DualTower E.rates n) :
    dual E n t ht (GibbsState.dualState E.rates E.halfLine n p) =
      ENNReal.ofReal (PackedSpectralLaw.spectralRow E true
        (BoundedSpectralMeasure.dualMeasure E) n t (GibbsTower.dualTop E.rates n p)) *
      GibbsTower.dualWeight E.rates E.halfLine n p := by
  exact GibbsState.dualStateLaw_apply E.positive E.halfLine n _ p

theorem original_map_top (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (original E n t ht).map (GibbsState.originalSquareTop n) =
      (top E false n t ht).map (fun x => fun i => (x.val i).val.toNat) :=
  GibbsState.originalStateLaw_map_top E.positive E.halfLine n _

theorem dual_map_top (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (dual E n t ht).map (GibbsState.dualSquareTop n) =
      (top E true n t ht).map (fun x => fun i => (x.val i).val.toNat) :=
  GibbsState.dualStateLaw_map_top E.positive E.halfLine n _

def originalMeasure (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Measure (State (2 * n + 1)) := (original E n t ht).toMeasure

def dualMeasure (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Measure (State (2 * n + 2)) := (dual E n t ht).toMeasure

instance originalMeasure_probability (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) : IsProbabilityMeasure (originalMeasure E n t ht) := by
  unfold originalMeasure
  infer_instance

instance dualMeasure_probability (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) : IsProbabilityMeasure (dualMeasure E n t ht) := by
  unfold dualMeasure
  infer_instance

theorem originalMeasure_admissible (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) : originalMeasure E n t ht {a | Admissible a} = 1 :=
  GibbsState.originalStateMeasure_admissible E.positive E.halfLine n _

theorem dualMeasure_admissible (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) : dualMeasure E n t ht {a | Admissible a} = 1 :=
  GibbsState.dualStateMeasure_admissible E.positive E.halfLine n _

end KM.CanonicalGibbsLaw
