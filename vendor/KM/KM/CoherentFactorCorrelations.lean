module

public import KM.CoherentFactorArrayInclusion
public import KM.CoherentFactorContourIdentification
public import KM.CoherentFactorKernelPrefix
public import KM.CoherentFactorSeparation
public import KM.PolynomialMultiplierIdentification
public import KM.PolynomialMultiplierCorrelations

/-! Theorem 10.4 for the actual coherent factor law. At the weak
endpoint the correlation kernel is the finite sum (99). The
support-enclosing contour (97) is available under separation. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial
namespace KM.CoherentFactorKernel
open BoundedPaths CoherentFactorLaw CountableGibbsCorrelations

theorem prefixKernel_gauge (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (p : ℝ[X]) (hp : p.eval 0 ≠ 0) (n d : ℕ)
    (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (z w : Fin d × ℕ) :
    (PolynomialMultiplierTransfers.prefixKernel E t p n d z w : ℂ) =
      ((E.rates.birth 0 : ℂ)^(z.1.val/2))⁻¹ *
        finiteKernel E.rates (BoundedSpectralMeasure.measure E) t p
          (sourcePoint z) (sourcePoint w) *
      (E.rates.birth 0 : ℂ)^(w.1.val/2) := by
  rw [PolynomialMultiplierTransfers.prefixKernel_remainder E t ht p hp n d hlo hhi z w,
    finiteKernel_gauge_eq_prefixExpression E t p n d hhi z w]

/-- The endpoint-preserving determinant of (99) gives the actual
infinite-array occupation probabilities. -/
theorem bounded_factor_correlations (E : Environment) (hA : AdmissibleRates E.rates)
    (P : Parameters E.rates) :
    Correlations (arrayMeasure E.halfLine hA (BoundedSpectralMeasure.specification E) P)
      (paperFiniteKernel E.rates (BoundedSpectralMeasure.measure E) P.time (factorPolynomial P.factors)) := by
  let p := factorPolynomial P.factors
  let ν := arrayMeasure E.halfLine hA (BoundedSpectralMeasure.specification E) P
  have hp : p.eval 0 ≠ 0 := by simp [p]
  have hC : Correlations ν (finiteKernel E.rates (BoundedSpectralMeasure.measure E) P.time p) := by
    apply correlations_of_original_inclusion E.halfLine hA (BoundedSpectralMeasure.specification E) P
    intro n k z hz
    have h := PolynomialMultiplierTransfers.original_correlations E hA P n z hz
    have h' := (congrArg (fun x : ℝ => (x : ℂ)) h).trans (RingHom.map_det Complex.ofRealHom _)
    rw [h']
    have hg (i : Fin k) : ((E.rates.birth 0 : ℂ)^((z i).1.val/2)) ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by simpa using (E.positive.birth_nat_pos 0).ne'))
    have hdet := KernelGauge.det_gauge (fun i : Fin k => (E.rates.birth 0 : ℂ)^((z i).1.val/2))
      hg (Matrix.of fun i j => finiteKernel E.rates (BoundedSpectralMeasure.measure E) P.time p
        (sourcePoint (z i)) (sourcePoint (z j)))
    have hentries :
        (Matrix.of fun i j => (PolynomialMultiplierTransfers.prefixKernel E P.time p n (2*n+1)
          (z i) (z j) : ℂ)) =
        Matrix.of (fun i j =>
          ((E.rates.birth 0 : ℂ)^((z i).1.val/2))⁻¹ *
            finiteKernel E.rates (BoundedSpectralMeasure.measure E) P.time p
              (sourcePoint (z i)) (sourcePoint (z j)) *
            (E.rates.birth 0 : ℂ)^((z j).1.val/2)) := by
      ext i j
      simp only [Matrix.of_apply]
      exact prefixKernel_gauge E P.time P.time_nonneg p hp n (2*n+1) le_rfl
        (by omega) (z i) (z j)
    change (Matrix.of fun i j => (PolynomialMultiplierTransfers.prefixKernel E P.time p n (2*n+1)
      (z i) (z j) : ℂ)).det = _
    rw [hentries]
    exact hdet
  intro k z hz
  have h := hC k z hz
  change _ = (Matrix.of fun i j =>
    paperFiniteKernel E.rates (BoundedSpectralMeasure.measure E) P.time p (z i) (z j)).det
  rw [paperFiniteKernel_det]
  exact h

theorem factor_correlations {R : Rates} (hL : R.lattice = .halfLine) (hA : AdmissibleRates R)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support)
    (P : Parameters R) :
    Correlations (arrayMeasure hL hA hw P)
      (paperFiniteKernel R w P.time (factorPolynomial P.factors)) := by
  let E := CompactPaths.environment hA.1 hL hw hc
  have hW : w = BoundedSpectralMeasure.measure E := BoundedSpectralMeasure.unique E hw
  have hν : arrayMeasure E.halfLine hA (BoundedSpectralMeasure.specification E) P =
      arrayMeasure hL hA hw P := by
    apply lawSpec_unique hL hA hw P
    rw [hW]
    exact arrayMeasure_spec E.halfLine hA (BoundedSpectralMeasure.specification E) P
  rw [← hν, hW]
  exact bounded_factor_correlations E hA P

theorem factor_contour_correlations {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) (P : Parameters R) {r : ℝ}
    (hr : SeparatedRadius w P.time (factorPolynomial P.factors) r) :
    Correlations (arrayMeasure hL hA hw P)
      (contourKernel R w P.time (factorPolynomial P.factors) r) := by
  let E := CompactPaths.environment hA.1 hL hw hc
  have hW : w = BoundedSpectralMeasure.measure E := BoundedSpectralMeasure.unique E hw
  have hr' : SeparatedRadius (BoundedSpectralMeasure.measure E) P.time
    (factorPolynomial P.factors) r := by rwa [← hW]
  intro k z hz
  have h := factor_correlations hL hA hw hc P k z hz
  have hdet := paperFiniteKernel_det_eq_contour E P.time (factorPolynomial P.factors) hr' z
  rw [← hW] at hdet
  exact h.trans hdet

/-- Exact repaired Theorem 10.4 at the source parameter range (91).
The required law has the literal normalized-link cylinders and is
unique. It has the finite-sum correlations at all weak parameters and
the contour correlations at every separated radius. -/
theorem theorem104 {R : Rates} (hL : R.lattice = .halfLine) (hA : AdmissibleRates R)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support)
    (t : ℝ) (ht : 0 ≤ t) {m : ℕ} (α : Fin m → ℝ) (hα : SourceRange R α) :
    let P := ofSourceRange hA.1 hL hw hc t ht α hα
    let p := factorPolynomial (List.ofFn α)
    ∃! μ : Measure InfiniteState, LawSpec hL (w := w) P μ ∧
      Correlations μ (paperFiniteKernel R w t p) ∧
      ∀ r : ℝ, SeparatedRadius w t p r → Correlations μ (contourKernel R w t p r) := by
  let P := ofSourceRange hA.1 hL hw hc t ht α hα
  refine ⟨arrayMeasure hL hA hw P,
    ⟨arrayMeasure_spec hL hA hw P, factor_correlations hL hA hw hc P, ?_⟩, ?_⟩
  · intro r hr
    exact factor_contour_correlations hL hA hw hc P hr
  · intro μ hμ
    exact lawSpec_unique hL hA hw P μ hμ.1

#print axioms theorem104
end KM.CoherentFactorKernel
