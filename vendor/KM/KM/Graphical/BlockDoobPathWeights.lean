module

public import KM.Graphical.BlockDoobPathHistory
public import KM.Graphical.BlockDoobProjection

/-! Reweighting the actual joint clock intervals by the terminal harmonic
factor. The weights multiply across physical cuts, and the one-interval
mass is exactly the source Doob transform. -/
@[expose] public section
noncomputable section
open scoped ENNReal NNReal

namespace KM.Graphical.BlockDoobPathHistory

open BlockKernels BlockFlowProbability BlockFlowDifferences BlockDoobProjection

/-- The quotient includes both the source rate weight and the lower-row
eigenfunction. The exponential is evaluated at elapsed duration. -/
def durationWeight {α : Type*} (w : α → ℝ) (c t : ℝ) (a b : α) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-c*t) * (w b / w a))

theorem durationWeight_split {α : Type*} (w : α → ℝ) (hw : ∀ x, 0 < w x)
    (c s t : ℝ) (a z b : α) :
    durationWeight w c (s+t) a b = durationWeight w c s a z * durationWeight w c t z b := by
  unfold durationWeight
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (div_nonneg (hw _).le (hw _).le)),
    mul_add, Real.exp_add]
  congr 1
  field_simp [(hw a).ne', (hw z).ne']

private theorem tilted_mass {α : Type*} (P : ℝ → α → α → ℝ) (w h : α → ℝ)
    (t c : ℝ) (a b : α) (m : ℝ≥0∞)
    (hw : ∀ x, 0 < w x) (hh : ∀ x, 0 < h x)
    (he : ENNReal.ofReal (P t a b) = ENNReal.ofReal (w b / w a) * m) :
    ENNReal.ofReal (BlockDoobProjectionAlgebra.kernel P h c t a b) =
      durationWeight (fun a => w a * h a) c t a b * m := by
  have hfac : BlockDoobProjectionAlgebra.kernel P h c t a b =
      (Real.exp (-c*t) * (h b / h a)) * P t a b := by
    unfold BlockDoobProjectionAlgebra.kernel DoobTransform.scale
    simp only [div_eq_mul_inv]
    ring
  rw [hfac, ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le
    (div_nonneg (hh _).le (hh _).le)), he, ← mul_assoc]
  unfold durationWeight
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le
    (div_nonneg (hh _).le (hh _).le))]
  congr 2
  field_simp [(hw a).ne', (hh a).ne']

def upHarmonicWeight (R : Rates) {n : ℕ} (h : Chamber R.lattice n → ℝ)
    (a : UpState R n) : ℝ :=
  upWeight R a * h a.y

def sameHarmonicWeight (R : Rates) {n : ℕ} (h : Chamber R.lattice n → ℝ)
    (a : SameState R n) : ℝ :=
  sameWeight R a * h a.y

theorem upHarmonicWeight_pos (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (hh : ∀ x, 0 < h x) (a : UpState R n) :
    0 < upHarmonicWeight R h a :=
  mul_pos (upWeight_pos R hR a) (hh a.y)

theorem sameHarmonicWeight_pos (R : Rates) (hR : PositiveRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (hh : ∀ x, 0 < h x) (a : SameState R n) :
    0 < sameHarmonicWeight R h a :=
  mul_pos (sameWeight_pos R hR a) (hh a.y)

theorem upInterval_tilt (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (hh : ∀ x, 0 < h x) (c : ℝ)
    (s t : ℝ≥0) (hst : s ≤ t) (a b : UpState R n) :
    durationWeight (upHarmonicWeight R h) c (↑(t-s) : ℝ) a b *
        law R ((upClock R n).interval s t a b) =
      ENNReal.ofReal (upKernelH R h c (↑(t-s) : ℝ) a b) := by
  symm
  apply tilted_mass (upKernel R) (upWeight R) (h ∘ UpState.y) _ c a b
    (law R ((upClock R n).interval s t a b)) (upWeight_pos R hA.1) (fun a => hh a.y)
  change ENNReal.ofReal (upKernel R (↑(t-s) : ℝ) a b) =
    ENNReal.ofReal (upWeight R b / upWeight R a) * law R (upEvent R s t a b)
  rw [ofReal_upKernel_eq_upJointMass R hA (t-s), upJointMass,
    upEvent_stationary R hA s t s.2 (show (s : ℝ) ≤ t from hst), NNReal.coe_sub hst]

theorem sameInterval_tilt (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (h : Chamber R.lattice n → ℝ) (hh : ∀ x, 0 < h x) (c : ℝ)
    (s t : ℝ≥0) (hst : s ≤ t) (a b : SameState R n) :
    durationWeight (sameHarmonicWeight R h) c (↑(t-s) : ℝ) a b *
        law (dualRates R) ((sameClock R n).interval s t a b) =
      ENNReal.ofReal (sameKernelH R h c (↑(t-s) : ℝ) a b) := by
  symm
  apply tilted_mass (sameKernel R) (sameWeight R) (h ∘ SameState.y) _ c a b
    (law (dualRates R) ((sameClock R n).interval s t a b)) (sameWeight_pos R hA.1) (fun a => hh a.y)
  change ENNReal.ofReal (sameKernel R (↑(t-s) : ℝ) a b) =
    ENNReal.ofReal (sameWeight R b / sameWeight R a) * law (dualRates R) (sameEvent R s t a b)
  rw [ofReal_sameKernel_eq_sameJointMass R hA (t-s), sameJointMass,
    sameEvent_stationary R hA s t s.2 (show (s : ℝ) ≤ t from hst), NNReal.coe_sub hst]

/-- Product of transformed kernels through finitely many prescribed states,
including the transition from the latest observation to the prescribed end. -/
def terminalHistoryMass {α : Type*} (K : ℝ≥0 → α → α → ℝ≥0∞) :
    ℝ≥0 → α → α → List (ℝ≥0 × α) → ℝ≥0∞
  | T, a, b, [] => K T a b
  | T, a, b, (s,z)::L => terminalHistoryMass K s a z L * K (T-s) z b

def observationMass {α : Type*} (K : ℝ≥0 → α → α → ℝ≥0∞) (a : α) :
    List (ℝ≥0 × α) → ℝ≥0∞
  | [] => 1
  | (s,b)::L => terminalHistoryMass K s a b L

theorem ClockSystem.weighted_history {α : Type*} {p q : ℕ} (C : ClockSystem α p q)
    (w : α → ℝ) (hw : ∀ x, 0 < w x) (c : ℝ) (K : ℝ≥0 → α → α → ℝ≥0∞)
    (hInterval : ∀ s t : ℝ≥0, s ≤ t → ∀ a b,
      durationWeight w c (↑(t-s) : ℝ) a b * law C.rates (C.interval s t a b) = K (t-s) a b)
    (T : ℝ≥0) (a b : α) (L : List (ℝ≥0 × α)) (hValid : Valid T L) :
    durationWeight w c T a b * C.historyMass T a b L = terminalHistoryMass K T a b L := by
  induction L generalizing T b with
  | nil =>
    simpa only [ClockSystem.historyMass, terminalHistoryMass, tsub_zero] using
      hInterval 0 T zero_le a b
  | cons e L ih =>
    rcases e with ⟨s,z⟩
    have hd : (↑s : ℝ) + (↑(T-s) : ℝ) = (↑T : ℝ) := by
      rw [NNReal.coe_sub hValid.1]
      ring
    calc
      _ = (durationWeight w c s a z * C.historyMass s a z L) *
            (durationWeight w c (↑(T-s) : ℝ) z b * law C.rates (C.interval s T z b)) := by
          rw [← hd, durationWeight_split w hw c _ _ a z b]
          simp only [ClockSystem.historyMass]
          ac_rfl
      _ = _ := by rw [ih s z hValid.2, hInterval s T hValid.1 z b]; rfl

theorem terminalHistoryMass_tsum {α : Type*} (K : ℝ≥0 → α → α → ℝ≥0∞)
    (hK : ∀ t x, ∑' y, K t x y = 1)
    (T : ℝ≥0) (a : α) (L : List (ℝ≥0 × α)) :
    (∑' b, terminalHistoryMass K T a b L) = observationMass K a L := by
  cases L with
  | nil => exact hK T a
  | cons e L =>
    rcases e with ⟨s,z⟩
    simp only [terminalHistoryMass, observationMass, ENNReal.tsum_mul_left, hK, mul_one]

theorem stochastic_mass_row {α : Type*} (K : ℝ → α → α → ℝ)
    (hK : DetStructures.StochasticSemigroup K) (t : ℝ≥0) (a : α) :
    (∑' b, ENNReal.ofReal (K t a b)) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (hK.1 t t.2 a) (hK.2.1 t t.2 a).1,
    (hK.2.1 t t.2 a).2, ENNReal.ofReal_one]

#print axioms upInterval_tilt
#print axioms sameInterval_tilt
#print axioms ClockSystem.weighted_history

end KM.Graphical.BlockDoobPathHistory
