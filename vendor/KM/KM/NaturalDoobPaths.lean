module

public import KM.NaturalDoobSegments
public import KM.UnitSegmentGlue

/-! Actual infinite-time noncolliding càdlàg probability paths obtained from
the explicit canonical Doob unit-segment kernel. The meaning-carrying law
is the pushforward of the actual Ionescu--Tulcea segment probability. This
module proves path regularity, initial state, all-time noncollision and the
literal closed-unit segment correspondence. Identifying arbitrary global
source finite-dimensional distributions is a separate checked obligation. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators
namespace KM.NaturalDoobPaths
open Graphical NaturalKilledProcess

abbrev Sample (n : ℕ) := NaturalDoobSegments.Sample n
abbrev Path (n : ℕ) := NaturalDoobHorizon.Sample n

                                                                          
                                                 
def process (n : ℕ) (t : ℝ) (ω : Sample n) : NaturalKilledProcess.State (n+1) :=
  UnitSegmentGlue.glue ω t

theorem process_measurable (n : ℕ) (t : ℝ) : Measurable (process n t) :=
  UnitSegmentGlue.glue_measurable t

theorem process_cadlag (n : ℕ) (ω : Sample n) : IsCadlag (fun t => process n t ω) :=
  UnitSegmentGlue.glue_isCadlag ω

/-- Actual probability on complete càdlàg paths, with the inherited
evaluation sigma algebra. No Skorokhod Borel assertion is used. -/
def pathLaw (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) : Measure (Path n) :=
  (NaturalDoobSegments.trajectoryLaw R hR hL hN n x).map UnitSegmentGlue.pathMap

instance pathLaw_probability (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) : IsProbabilityMeasure (pathLaw R hR hL hN n x) :=
  (Measure.isProbabilityMeasure_map_iff UnitSegmentGlue.pathMap_measurable.aemeasurable).mpr inferInstance

/-- One common event identifies each complete closed unit interval with
its actually sampled path segment, including both integer endpoints. -/
theorem ae_closed_unit (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) :
    ∀ᵐ ω ∂NaturalDoobSegments.trajectoryLaw R hR hL hN n x,
      ∀ k : ℕ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        process n ((k : ℝ)+u) ω = PathSpace.eval u (ω k) := by
  filter_upwards [NaturalDoobSegments.ae_endpoint_gluing R hR hL hN n x] with ω hω k u hu hu1
  exact UnitSegmentGlue.glue_closed_unit ω hω k u hu hu1

/-- Whole-time noncollision holds on a single event, simultaneously for
all nonnegative real times. Every live value carries strict order and
coordinate nonnegativity in its actual subtype. -/
theorem ae_process_live (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) :
    ∀ᵐ ω ∂NaturalDoobSegments.trajectoryLaw R hR hL hN n x,
      ∀ t : ℝ, 0 ≤ t → process n t ω ≠ none := by
  filter_upwards [NaturalDoobSegments.ae_all_live R hR hL hN n x] with ω hω t ht
  have hlow : 0 ≤ t-(⌊t⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le ht)
  have hhigh : t-(⌊t⌋₊ : ℝ) ≤ 1 := by have := Nat.lt_floor_add_one t; linarith
  simpa only [process,UnitSegmentGlue.glue,ite_eq_left ht,PathSpace.eval] using hω ⌊t⌋₊ _ hlow hhigh

/-- The path-space probability itself is concentrated on paths live at
all nonnegative real times. Countably many closed horizons justify the
unbounded-time event, rather than a separate almost-sure event per time. -/
theorem ae_path_live (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) :
    ∀ᵐ f ∂pathLaw R hR hL hN n x, ∀ t : ℝ, 0 ≤ t → PathSpace.eval t f ≠ none := by
  have hNlive (N : ℕ) : ∀ᵐ f ∂pathLaw R hR hL hN n x,
      NaturalDoobHorizon.HorizonLive n N f := by
    rw [pathLaw,ae_map_iff UnitSegmentGlue.pathMap_measurable.aemeasurable
      (NaturalDoobHorizon.measurableSet_horizonLive n N (Nat.cast_nonneg N))]
    filter_upwards [ae_process_live R hR hL hN n x] with ω hω t ht _
    exact hω t ht
  filter_upwards [ae_all_iff.mpr hNlive] with f hf t ht
  exact hf ⌈t⌉₊ t ht (Nat.le_ceil t)

/-- The actual global path starts at the prescribed source chamber. -/
theorem ae_initial (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) :
    ∀ᵐ f ∂pathLaw R hR hL hN n x, PathSpace.eval 0 f = some (chamberLive hL x) := by
  rw [pathLaw,ae_map_iff UnitSegmentGlue.pathMap_measurable.aemeasurable
    (measurableSet_eq_fun (PathSpace.measurable_eval 0) measurable_const)]
  filter_upwards [NaturalDoobSegments.ae_initial R hR hL hN n x] with ω hω
  change UnitSegmentGlue.glue ω 0 = some (chamberLive hL x)
  have he := UnitSegmentGlue.glue_natCast ω 0
  simp only [Nat.cast_zero] at he
  rw [he]
  simpa only [PathSpace.eval] using hω

/-- The complete first closed unit restriction has precisely the original
explicit horizon-one Doob path law, not just its endpoint distribution. -/
theorem first_unit_restriction (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) :
    (pathLaw R hR hL hN n x).map (NaturalDoobHorizon.restrictPath n 1) =
      (NaturalDoobHorizon.law R hL n 1 x).map (NaturalDoobHorizon.restrictPath n 1) := by
  rw [pathLaw,Measure.map_map (NaturalDoobHorizon.restrictPath_measurable n 1)
    UnitSegmentGlue.pathMap_measurable]
  have he : (fun ω : Sample n => NaturalDoobHorizon.restrictPath n 1 (UnitSegmentGlue.pathMap ω)) =ᵐ[
      NaturalDoobSegments.trajectoryLaw R hR hL hN n x]
      (fun ω => NaturalDoobHorizon.restrictPath n 1 (ω 0)) := by
    filter_upwards [ae_closed_unit R hR hL hN n x] with ω hω
    funext t
    simpa only [process,NaturalDoobHorizon.restrictPath,PathSpace.eval,UnitSegmentGlue.pathMap,
      Nat.cast_zero,zero_add] using hω 0 t.val t.property.1 t.property.2
  calc
    _ = (NaturalDoobSegments.trajectoryLaw R hR hL hN n x).map
        (fun ω => NaturalDoobHorizon.restrictPath n 1 (ω 0)) := Measure.map_congr he
    _ = ((NaturalDoobSegments.trajectoryLaw R hR hL hN n x).map (fun ω => ω 0)).map
        (NaturalDoobHorizon.restrictPath n 1) :=
      (Measure.map_map (NaturalDoobHorizon.restrictPath_measurable n 1) (measurable_pi_apply 0)).symm
    _ = _ := by rw [NaturalDoobSegments.trajectoryLaw_map_zero R hR hL hN n x]

#print axioms pathLaw_probability
#print axioms process_cadlag
#print axioms ae_path_live
#print axioms ae_initial
#print axioms first_unit_restriction
end KM.NaturalDoobPaths
