module

public import KM.NaturalHarmonicSemigroups
public import KM.Graphical.NaturalKilledProcess
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Actual finite-horizon original canonical Doob paths, source §2.3.
The measure is the terminal-density tilt of the constructed killed càdlàg
law. This module asserts neither infinite-horizon consistency nor a Markov
or FDD property merely from the terminal tilt. The inherited evaluation
sigma algebra and closed-time chamber exit retain their original meaning. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace KM.NaturalDoobHorizon
open Graphical NaturalKilledProcess

abbrev Sample (n : ℕ) := PathSpace.Space (NaturalKilledProcess.State (n + 1))

/-- The canonical terminal density is zero at the cemetery. -/
def stateDensity (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (x : Chamber R.lattice (n + 1)) : NaturalKilledProcess.State (n + 1) → ℝ≥0∞
  | none => 0
  | some y => ENNReal.ofReal
      (RecursiveHarmonic.original R hL n (liveChamber hL y) /
        RecursiveHarmonic.original R hL n x)

def density (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (T : ℝ) (x : Chamber R.lattice (n + 1)) (f : Sample n) : ℝ≥0∞ :=
  stateDensity R hL n x (PathSpace.eval T f)

theorem density_measurable (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (T : ℝ) (x : Chamber R.lattice (n + 1)) : Measurable (density R hL n T x) :=
  (measurable_of_countable (stateDensity R hL n x)).comp (PathSpace.measurable_eval T)

/-- Explicit actual finite-horizon tilted measure on càdlàg killed paths. -/
def law (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (T : ℝ) (x : Chamber R.lattice (n + 1)) : Measure (Sample n) :=
  (cadlagLaw R (UnboundedKilledPaths.chamberNaturals x)).withDensity
    (density R hL n T x)

theorem liveChamber_chamberLive {R : Rates} (hL : R.lattice = .halfLine)
    {k : ℕ} (y : Chamber R.lattice k) : liveChamber hL (chamberLive hL y) = y := by
  apply Subtype.ext
  rfl

@[simp] theorem density_of_endpoint (R : Rates) (hL : R.lattice = .halfLine)
    (n : ℕ) (T : ℝ) (x y : Chamber R.lattice (n + 1)) (f : Sample n)
    (hf : PathSpace.eval T f = some (chamberLive hL y)) :
    density R hL n T x f = ENNReal.ofReal
      (RecursiveHarmonic.original R hL n y / RecursiveHarmonic.original R hL n x) := by
  simp only [density,hf,stateDensity,liveChamber_chamberLive]

/-- Exact countable disintegration of the explicit density over live
terminal endpoints. It is proved pointwise, including the cemetery. -/
theorem density_eq_tsum (R : Rates) (hL : R.lattice = .halfLine)
    (n : ℕ) (T : ℝ) (x : Chamber R.lattice (n + 1)) (f : Sample n) :
    density R hL n T x f = ∑' y : Chamber R.lattice (n + 1),
      {g : Sample n | PathSpace.eval T g = some (chamberLive hL y)}.indicator
        (fun _ => ENNReal.ofReal (RecursiveHarmonic.original R hL n y /
          RecursiveHarmonic.original R hL n x)) f := by
  cases he : PathSpace.eval T f with
  | none => simp [density,he,stateDensity]
  | some z =>
    rw [tsum_eq_single (liveChamber hL z)]
    · simp only [density,he,stateDensity]
      simp only [Set.indicator_of_mem (show f ∈ {g : Sample n |
        PathSpace.eval T g = some (chamberLive hL (liveChamber hL z))} by
          simp only [mem_ofPred_eq,chamberLive_liveChamber,he])]
    · intro y hy
      apply Set.indicator_of_notMem
      intro hf
      have hz : chamberLive hL y = z := Option.some.inj (hf.symm.trans he)
      exact hy (by rw [← hz,liveChamber_chamberLive])

/-- Literal terminal singleton distribution is the source canonical
h-transform of the original killed determinant. -/
theorem terminal_endpoint (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (n : ℕ) (T : ℝ) (hT : 0 ≤ T) (x y : Chamber R.lattice (n + 1)) :
    law R hL n T x {f | PathSpace.eval T f = some (chamberLive hL y)} =
      ENNReal.ofReal (DoobTransform.original R hL n T x y) := by
  have hm : MeasurableSet {f : Sample n | PathSpace.eval T f = some (chamberLive hL y)} :=
    measurableSet_eq_fun (PathSpace.measurable_eval T) measurable_const
  rw [law,withDensity_apply _ hm]
  calc
    _ = ∫⁻ _ in {f : Sample n | PathSpace.eval T f = some (chamberLive hL y)},
        ENNReal.ofReal (RecursiveHarmonic.original R hL n y /
          RecursiveHarmonic.original R hL n x)
        ∂cadlagLaw R (UnboundedKilledPaths.chamberNaturals x) :=
      setLIntegral_congr_fun hm (fun f hf => density_of_endpoint R hL n T x y f hf)
    _ = ENNReal.ofReal (RecursiveHarmonic.original R hL n y /
          RecursiveHarmonic.original R hL n x) * ENNReal.ofReal (kmDet R false T x y) := by
      rw [lintegral_const]
      simp only [Measure.restrict_apply MeasurableSet.univ,univ_inter]
      rw [cadlagLaw_live_endpoint hR hL hN (n+1) T hT x y]
    _ = _ := by
      rw [← ENNReal.ofReal_mul (div_nonneg
        ((RecursiveHarmonic.positive hR hL n).1 y).le
        ((RecursiveHarmonic.positive hR hL n).1 x).le)]
      congr 1
      simp only [DoobTransform.original,DoobTransform.scale]
      ring

/-- Normalization is a convergent terminal endpoint sum, whose value one
comes from the proved canonical harmonicity, with no mass premise supplied. -/
theorem law_univ (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (n : ℕ) (T : ℝ) (hT : 0 ≤ T) (x : Chamber R.lattice (n + 1)) :
    law R hL n T x univ = 1 := by
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simp_rw [density_eq_tsum R hL n T x]
  rw [lintegral_tsum]
  · calc
      _ = ∑' y : Chamber R.lattice (n + 1),
          law R hL n T x {f | PathSpace.eval T f = some (chamberLive hL y)} := by
        apply tsum_congr
        intro y
        have hm : MeasurableSet {f : Sample n | PathSpace.eval T f = some (chamberLive hL y)} :=
          measurableSet_eq_fun (PathSpace.measurable_eval T) measurable_const
        rw [lintegral_indicator hm]
        rw [law,withDensity_apply _ hm]
        exact (setLIntegral_congr_fun hm
          (fun f hf => density_of_endpoint R hL n T x y f hf)).symm
      _ = ∑' y, ENNReal.ofReal (DoobTransform.original R hL n T x y) :=
        tsum_congr (fun y => terminal_endpoint R hR hL hN n T hT x y)
      _ = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (DoobTransform.natural_original_nonneg R hR hL n T hT x)
          (DoobTransform.natural_original_hasSum R hR hL hN n T hT x).summable,
          (DoobTransform.natural_original_hasSum R hR hL hN n T hT x).tsum_eq,
          ENNReal.ofReal_one]
  · intro y
    exact (measurable_const.indicator
      (measurableSet_eq_fun (PathSpace.measurable_eval T) measurable_const)).aemeasurable

theorem law_probability (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (n : ℕ) (T : ℝ) (hT : 0 ≤ T) (x : Chamber R.lattice (n + 1)) :
    IsProbabilityMeasure (law R hL n T x) := ⟨law_univ R hR hL hN n T hT x⟩

/-- Entire closed-horizon survival, expressed on actual càdlàg paths. -/
def HorizonLive (n : ℕ) (T : ℝ) (f : Sample n) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ T → PathSpace.eval t f ≠ none

theorem measurableSet_horizonLive (n : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    MeasurableSet {f : Sample n | HorizonLive n T f} :=
  RationalSafety.measurableSet_safety (fun z : NaturalKilledProcess.State (n+1) => z ≠ none)
    ((measurableSet_singleton none).compl) T hT

/-- Absorption of the actual killed process forces all earlier states to
be live whenever its terminal state is live, on one common measurable event. -/
theorem base_ae_terminal_live (R : Rates) (n : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (x : Chamber R.lattice (n+1)) :
    ∀ᵐ f ∂cadlagLaw R (UnboundedKilledPaths.chamberNaturals x),
      PathSpace.eval T f ≠ none → HorizonLive n T f := by
  have hm : MeasurableSet {f : Sample n |
      PathSpace.eval T f ≠ none → HorizonLive n T f} := by
    convert (measurableSet_eq_fun (PathSpace.measurable_eval T)
      (measurable_const (a := (none : NaturalKilledProcess.State (n+1))))).union
      (measurableSet_horizonLive n T hT) using 1
    ext f
    simp only [mem_ofPred_eq,mem_union]
    tauto
  rw [cadlagLaw,PathSpace.processLaw,ae_map_iff
    (PathSpace.measurable_pathMap _ _ (process_measurable R _)).aemeasurable hm]
  apply ae_of_all
  intro ω hterm t _ htT hnone
  exact hterm (process_absorbing R _ ω htT hnone)

/-- Under the actual tilted law, the entire closed interval consists of
strictly ordered nonnegative live rows. The common event quantifies all real
times; it is not a separate endpoint assertion at each fixed time. -/
theorem ae_horizonLive (R : Rates) (hL : R.lattice = .halfLine)
    (n : ℕ) (T : ℝ) (hT : 0 ≤ T) (x : Chamber R.lattice (n+1)) :
    ∀ᵐ f ∂law R hL n T x, HorizonLive n T f := by
  rw [law,ae_withDensity_iff (density_measurable R hL n T x)]
  filter_upwards [base_ae_terminal_live R n T hT x] with f hf hd
  apply hf
  intro hn
  apply hd
  simp only [density,hn,stateDensity]

/-- The terminal tilt preserves the actual deterministic initial chamber. -/
theorem ae_initial (R : Rates) (hL : R.lattice = .halfLine)
    (n : ℕ) (T : ℝ) (x : Chamber R.lattice (n+1)) :
    ∀ᵐ f ∂law R hL n T x, PathSpace.eval 0 f = some (chamberLive hL x) := by
  have hb : ∀ᵐ f ∂cadlagLaw R (UnboundedKilledPaths.chamberNaturals x),
      PathSpace.eval 0 f = some (chamberLive hL x) := by
    rw [cadlagLaw,PathSpace.processLaw,ae_map_iff
      (PathSpace.measurable_pathMap _ _ (process_measurable R _)).aemeasurable
      (measurableSet_eq_fun (PathSpace.measurable_eval 0) measurable_const)]
    exact ae_of_all _ (process_initial_chamber hL x)
  rw [law,ae_withDensity_iff (density_measurable R hL n T x)]
  filter_upwards [hb] with f hf _
  exact hf

/-- The terminal cemetery has exactly zero tilted mass. -/
theorem terminal_cemetery (R : Rates) (hL : R.lattice = .halfLine)
    (n : ℕ) (T : ℝ) (x : Chamber R.lattice (n+1)) :
    law R hL n T x {f | PathSpace.eval T f = none} = 0 := by
  have hm : MeasurableSet {f : Sample n | PathSpace.eval T f = none} :=
    measurableSet_eq_fun (PathSpace.measurable_eval T) measurable_const
  rw [law,withDensity_apply _ hm]
  apply setLIntegral_eq_zero hm
  intro f hf
  change PathSpace.eval T f = none at hf
  simp [density,hf,stateDensity]

#print axioms terminal_endpoint
#print axioms law_probability
#print axioms ae_horizonLive
#print axioms ae_initial
end KM.NaturalDoobHorizon
