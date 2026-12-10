module

public import KM.SpectralBounds
public import KM.BoundedDuality

/-! Actual one-particle paths under the compact spectral hypothesis of
Theorem 1.3. The spectral measure is supplied explicitly; its existence and
identification with the minimal finite-box kernel remain separate targets. -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace KM.CompactPaths

/-- Compactness supplies the numerical bound; this does not add a bounded-rate
assumption to the compact spectral setup. -/
def environment {R : Rates} {w : Measure ℝ} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) : BoundedPaths.Environment := by
  let H := exists_common_rate_bound_of_isCompact_support hR hL hw hc
  exact {
    rates := R
    halfLine := hL
    positive := hR
    clock := Classical.choose H
    clock_pos := (Classical.choose_spec H).1
    original_bound := (Classical.choose_spec H).2.1
    dual_bound := (Classical.choose_spec H).2.2 }

@[simp] theorem environment_rates {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support) :
    (environment hR hL hw hc).rates = R := rfl

/-- Constructed probability law of the original or killed-dual sample path. -/
def law {R : Rates} {w : Measure ℝ} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) (dual : Bool) (x : BoundedPaths.State) :
    Measure BoundedPaths.Sample :=
  BoundedPaths.pathLaw (environment hR hL hw hc) dual x

instance law_probability {R : Rates} {w : Measure ℝ} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) (dual : Bool) (x : BoundedPaths.State) :
    IsProbabilityMeasure (law hR hL hw hc dual x) :=
  BoundedPaths.pathLaw_probability _ _ _

/-- Siegmund duality on the actual two path spaces in the compact case.
The dual upper event excludes its cemetery state, as required at the wall. -/
theorem path_duality {R : Rates} {w : Measure ℝ} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) (t : ℝ) (ht : 0 ≤ t) (x y : ℕ) :
    law hR hL hw hc false (some x) (BoundedDuality.LowerEvent t y) =
      law hR hL hw hc true (some y) (BoundedDuality.UpperEvent t x) :=
  BoundedDuality.pathLaw_lower_eq_dual_upper _ t ht x y

end KM.CompactPaths
