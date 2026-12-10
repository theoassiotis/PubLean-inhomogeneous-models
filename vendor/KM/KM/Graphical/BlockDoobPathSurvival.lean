module

public import KM.Graphical.BlockDoobPathHorizon

/-! The raw two-level clock measures on surviving closed horizons, with
the source reversible weights in (15) and (18). They are finite measures.
Their finite observation laws retain the terminal survival mass. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace KM.Graphical.BlockDoobPathHistory

open BlockKernels BlockFlowProbability BlockFlowDifferences BlockDoobProjection

private theorem upHarmonicWeight_one (R : Rates) (n : ℕ) :
    upHarmonicWeight R (fun _ : Chamber R.lattice n => 1) = upWeight R := by
  funext a
  simp only [upHarmonicWeight, mul_one]

private theorem sameHarmonicWeight_one (R : Rates) (n : ℕ) :
    sameHarmonicWeight R (fun _ : Chamber R.lattice n => 1) = sameWeight R := by
  funext a
  simp only [sameHarmonicWeight, mul_one]

def upSurvivalLaw (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (T : ℝ≥0) (a : UpState R n) : Measure (Segment (UpState R n)) :=
  (upClock R n).horizon (upWeight R) 0 T a (ae_upClock_observe_isCadlag R hA T a)

def sameSurvivalLaw (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (T : ℝ≥0) (a : SameState R n) : Measure (Segment (SameState R n)) :=
  (sameClock R n).horizon (sameWeight R) 0 T a (ae_sameClock_observe_isCadlag R hA T a)

theorem upInterval_raw (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ≥0) (hst : s ≤ t) (a b : UpState R n) :
    durationWeight (upWeight R) 0 (↑(t-s) : ℝ) a b * law R ((upClock R n).interval s t a b) =
      ENNReal.ofReal (upKernel R (↑(t-s) : ℝ) a b) := by
  simpa only [upHarmonicWeight_one, mul_one, upKernelH, BlockDoobProjectionAlgebra.kernel,
    DoobTransform.scale, Function.comp_apply, div_one, neg_zero, zero_mul, Real.exp_zero, one_mul] using
    upInterval_tilt R hA (fun _ => 1) (fun _ => zero_lt_one) 0 s t hst a b

theorem sameInterval_raw (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (s t : ℝ≥0) (hst : s ≤ t) (a b : SameState R n) :
    durationWeight (sameWeight R) 0 (↑(t-s) : ℝ) a b *
        law (dualRates R) ((sameClock R n).interval s t a b) =
      ENNReal.ofReal (sameKernel R (↑(t-s) : ℝ) a b) := by
  simpa only [sameHarmonicWeight_one, mul_one, sameKernelH, BlockDoobProjectionAlgebra.kernel,
    DoobTransform.scale, Function.comp_apply, div_one, neg_zero, zero_mul, Real.exp_zero, one_mul] using
    sameInterval_tilt R hA (fun _ => 1) (fun _ => zero_lt_one) 0 s t hst a b

theorem ClockSystem.horizon_unnormalized_observations {α : Type*} {p q : ℕ}
    (C : ClockSystem α p q) [TopologicalSpace (Option α)]
    [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)]
    (w : α → ℝ) (hw : ∀ a, 0 < w a) (c : ℝ) (hB : ∀ s t y, Measurable (C.backward s t y))
    (hinj : Function.Injective C.encode) (hd : ∀ z, Measurable (fun F => C.decode F z))
    (hgood : ∀ᵐ ω ∂law C.rates, C.Good ω)
    (K : ℝ≥0 → α → α → ℝ≥0∞)
    (hInterval : ∀ s t : ℝ≥0, s ≤ t → ∀ a b,
      durationWeight w c (↑(t-s) : ℝ) a b * law C.rates (C.interval s t a b) = K (t-s) a b)
    (T : ℝ≥0) (a : α) (hc : ∀ b, ∀ᵐ ω ∂law C.rates, IsCadlag (C.observe T a b ω))
    (L : List (ℝ≥0 × α)) (hL : Valid T L) :
    C.horizon w c T a hc (listCylinder L) = ∑' b, terminalHistoryMass K T a b L := by
  rw [C.horizon_history w c hB hinj T a hc L hL]
  apply tsum_congr
  intro b
  rw [C.history_probability hd hgood T a b L hL, C.weighted_history w hw c K hInterval T a b L hL]

def upRawMass (R : Rates) {n : ℕ} (t : ℝ≥0) (a b : UpState R n) : ℝ≥0∞ :=
  ENNReal.ofReal (upKernel R t a b)

def sameRawMass (R : Rates) {n : ℕ} (t : ℝ≥0) (a b : SameState R n) : ℝ≥0∞ :=
  ENNReal.ofReal (sameKernel R t a b)

theorem upSurvivalLaw_observations (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (T : ℝ≥0) (a : UpState R n) (L : List (ℝ≥0 × UpState R n)) (hL : ClockSystem.Valid T L) :
    upSurvivalLaw R hA T a (listCylinder L) = ∑' b, terminalHistoryMass (upRawMass R) T a b L :=
  (upClock R n).horizon_unnormalized_observations (upWeight R) (upWeight_pos R hA.1) 0
    (upClock_backward_measurable R n) (upClock_encode_injective R n) (upClock_measurable R n)
    (upClock_good R hA n) (upRawMass R) (upInterval_raw R hA) T a
    (ae_upClock_observe_isCadlag R hA T a) L hL

theorem sameSurvivalLaw_observations (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (T : ℝ≥0) (a : SameState R n) (L : List (ℝ≥0 × SameState R n)) (hL : ClockSystem.Valid T L) :
    sameSurvivalLaw R hA T a (listCylinder L) = ∑' b, terminalHistoryMass (sameRawMass R) T a b L :=
  (sameClock R n).horizon_unnormalized_observations (sameWeight R) (sameWeight_pos R hA.1) 0
    (sameClock_backward_measurable R n) (sameClock_encode_injective R n) (sameClock_measurable R n)
    (sameClock_good R hA n) (sameRawMass R) (sameInterval_raw R hA) T a
    (ae_sameClock_observe_isCadlag R hA T a) L hL

theorem upSurvivalLaw_mass (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (T : ℝ≥0) (a : UpState R n) :
    upSurvivalLaw R hA T a univ = ∑' b, upRawMass R T a b := by
  have he : listCylinder ([] : List (ℝ≥0 × UpState R n)) = univ := by ext f; simp [listCylinder]
  simpa only [he, terminalHistoryMass] using upSurvivalLaw_observations R hA T a [] trivial

theorem sameSurvivalLaw_mass (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (T : ℝ≥0) (a : SameState R n) :
    sameSurvivalLaw R hA T a univ = ∑' b, sameRawMass R T a b := by
  have he : listCylinder ([] : List (ℝ≥0 × SameState R n)) = univ := by ext f; simp [listCylinder]
  simpa only [he, terminalHistoryMass] using sameSurvivalLaw_observations R hA T a [] trivial

instance upSurvivalLaw_finite (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (T : ℝ≥0) (a : UpState R n) : IsFiniteMeasure (upSurvivalLaw R hA T a) := by
  refine ⟨?_⟩
  rw [upSurvivalLaw_mass]
  exact (BlockFlowLiteralProjection.upKernel_row_le_one R hA T a).trans_lt ENNReal.one_lt_top

instance sameSurvivalLaw_finite (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (T : ℝ≥0) (a : SameState R n) : IsFiniteMeasure (sameSurvivalLaw R hA T a) := by
  refine ⟨?_⟩
  rw [sameSurvivalLaw_mass]
  exact (BlockFlowLiteralProjection.sameKernel_row_le_one R hA T a).trans_lt ENNReal.one_lt_top

theorem ae_upSurvivalLaw_live (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (T : ℝ≥0) (a : UpState R n) :
    ∀ᵐ f ∂upSurvivalLaw R hA T a, DoobUnitPathChain.LiveThrough T f := by
  simpa only [upHorizonLaw, upSurvivalLaw, upHarmonicWeight_one] using
    upHorizonLaw_live R hA (fun _ => 1) 0 T a

theorem ae_sameSurvivalLaw_live (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (T : ℝ≥0) (a : SameState R n) :
    ∀ᵐ f ∂sameSurvivalLaw R hA T a, DoobUnitPathChain.LiveThrough T f := by
  simpa only [sameHorizonLaw, sameSurvivalLaw, sameHarmonicWeight_one] using
    sameHorizonLaw_live R hA (fun _ => 1) 0 T a

theorem ae_upSurvivalLaw_initial (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (T : ℝ≥0) (a : UpState R n) : ∀ᵐ f ∂upSurvivalLaw R hA T a, PathSpace.eval 0 f = some a := by
  simpa only [upHorizonLaw, upSurvivalLaw, upHarmonicWeight_one] using
    upHorizonLaw_initial R hA (fun _ => 1) 0 T a

theorem ae_sameSurvivalLaw_initial (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (T : ℝ≥0) (a : SameState R n) : ∀ᵐ f ∂sameSurvivalLaw R hA T a, PathSpace.eval 0 f = some a := by
  simpa only [sameHorizonLaw, sameSurvivalLaw, sameHarmonicWeight_one] using
    sameHorizonLaw_initial R hA (fun _ => 1) 0 T a

#print axioms upSurvivalLaw_observations
#print axioms sameSurvivalLaw_observations
#print axioms ae_upSurvivalLaw_live
#print axioms ae_sameSurvivalLaw_live

end KM.Graphical.BlockDoobPathHistory
