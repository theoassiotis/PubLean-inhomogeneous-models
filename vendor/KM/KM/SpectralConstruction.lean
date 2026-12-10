module

public import KM.JacobiMoments
public import KM.WeakPolynomialMoments
public import KM.WeakMomentCompactness
public import KM.DualSpectralMeasure

/-! Existence of an actual half-line orthogonality measure, without a rate
bound. Actual finite Jacobi measures have uniformly bounded polynomial
moments. Prokhorov supplies a probability subsequential limit; the proved
square-moment bounds justify passage of every polynomial product to it.
Uniqueness under the full unbounded natural-boundary assumptions is separate,
so this module does not assert the source `SpectralExistence : ∃!` target. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial Filter
open scoped Topology
namespace KM.SpectralConstruction

def approximation (R : Rates) (N : ℕ) : ProbabilityMeasure ℝ :=
  ⟨JacobiSpectral.measure R N, inferInstance⟩

theorem approximation_Iio_zero (R : Rates) (N : ℕ) :
    (approximation R N : Measure ℝ) (Set.Iio 0) = 0 := by
  have hae : ∀ᵐ x ∂JacobiSpectral.measure R N, 0 ≤ x := by
    filter_upwards [(JacobiSpectral.measure R N).support_mem_ae] with x hx
    exact JacobiSpectral.support_measure_nonneg R N hx
  simpa only [approximation, ProbabilityMeasure.coe_mk, Set.Iio, ae_iff, not_le] using hae

/-- The existence part is proved for every positive reflecting half-line
rate array, even before imposing the source natural-boundary conditions. -/
theorem exists_spectralMeasure {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) : ∃ w : Measure ℝ, SpectralMeasureSpec R w := by
  obtain ⟨C, _, hC⟩ := JacobiMoments.exists_uniform_integral_bound hR hL (X ^ 2)
  have hi (N : ℕ) : Integrable (fun x : ℝ => x ^ 2) (approximation R N : Measure ℝ) :=
    JacobiSpectral.integrable_measure R N _
  have hb (N : ℕ) : (∫ x : ℝ, x ^ 2 ∂(approximation R N : Measure ℝ)) ≤ C := by
    have h := (le_abs_self (∫ x : ℝ, x ^ 2 ∂JacobiSpectral.measure R N)).trans
      (by simpa only [eval_pow, eval_X] using hC N)
    exact h
  obtain ⟨ν, φ, hφ, hlim⟩ :=
    WeakMomentCompactness.exists_weakly_convergent_subsequence_of_secondMoment_bound
      (approximation R) hi hb
  refine ⟨ν, inferInstance, ?_, ?_⟩
  · exact WeakMomentCompactness.measure_Iio_zero_of_weak_limit hlim
      (fun n => approximation_Iio_zero R (φ n))
  · intro i j
    let p : Polynomial ℝ := Q R false i * Q R false j
    obtain ⟨D, _, hD⟩ := JacobiMoments.exists_uniform_integral_bound hR hL (p ^ 2)
    have hsq : ∀ᶠ n : ℕ in atTop,
        Integrable (fun x => p.eval x ^ 2) (approximation R (φ n) : Measure ℝ) ∧
          (∫ x, p.eval x ^ 2 ∂(approximation R (φ n) : Measure ℝ)) ≤ D := by
      apply Filter.Eventually.of_forall
      intro n
      refine ⟨JacobiSpectral.integrable_measure R (φ n) _, ?_⟩
      exact (le_abs_self _).trans (by simpa only [approximation, ProbabilityMeasure.coe_mk, eval_pow] using hD (φ n))
    have heq : ∀ᶠ n : ℕ in atTop,
        (∫ x, p.eval x ∂(approximation R (φ n) : Measure ℝ)) =
          if i = j then (weight R j)⁻¹ else 0 := by
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (max i j))] with n hn
      simpa only [approximation, ProbabilityMeasure.coe_mk, p, eval_mul] using JacobiSpectral.integral_Q_product hR hL (φ n) i j
        ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
    have h := WeakPolynomialMoments.polynomial_integral_eq_of_eventually_eq hlim p hsq heq
    simpa only [p, eval_mul] using h

/-- The actual dual density is available along with the constructed original
measure. This theorem asserts existence, not unbounded determinacy. -/
theorem exists_original_and_dual {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) :
    ∃ w : Measure ℝ, SpectralMeasureSpec R w ∧
      SpectralMeasureSpec (dualRates R) (dualSpectralMeasure R w) := by
  obtain ⟨w, hw⟩ := exists_spectralMeasure hR hL
  exact ⟨w, hw, spectralMeasureSpec_dualSpectralMeasure hR hL hw⟩

end KM.SpectralConstruction
