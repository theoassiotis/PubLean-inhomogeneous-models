module

public import KM.SpectralCoefficients
public import Mathlib.Analysis.Normed.Group.Tannery

/-! Actual raw spectral-coefficient decay for bounded nearest-neighbor
half-line chains. Finite-step propagation and Poisson summability supply the
decay; no Fourier-coefficient decay hypothesis is assumed. -/
@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter
open scoped BigOperators Topology
namespace KM.SpectralCoefficientDecay
open BoundedPaths FiniteBoxComparison

/-- A holding update changes a live position by at most one. Consequently a
fixed number of actual updates cannot reach a sufficiently distant lower
site, for either parity. -/
theorem matrixPower_eq_zero_of_far (E : Environment) (dual : Bool) (m n i : ℕ)
    (hfar : i + m < n) :
    DetStructures.matrixPower (holding E dual) m (some n) (some i) = 0 := by
  induction m generalizing n with
  | zero => simp [DetStructures.matrixPower, DetStructures.delta, show n ≠ i by omega]
  | succ m ih =>
    rw [DetStructures.matrixPower]
    dsimp only
    rw [holdingAction_eq_tsum]
    cases n with
    | zero => omega
    | succ n =>
      simp only [holdingAction, down]
      rw [ih (n+1) (by omega), ih (n+1+1) (by omega), ih n (by omega)]
      simp

/-- Every fixed actual holding power vanishes eventually as its starting
site tends to infinity. -/
theorem tendsto_matrixPower (E : Environment) (dual : Bool) (m i : ℕ) :
    Tendsto (fun n : ℕ => DetStructures.matrixPower (holding E dual) m (some n) (some i))
      atTop (𝓝 0) := by
  have hz : (fun n : ℕ => DetStructures.matrixPower (holding E dual) m (some n) (some i)) =ᶠ[atTop]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (i + m + 1)] with n hn
    exact matrixPower_eq_zero_of_far E dual m n i (by omega)
  exact (tendsto_congr' hz).2 tendsto_const_nhds

private theorem kernel_eq_tsum (E : Environment) (dual : Bool) (t : ℝ) (n i : ℕ) :
    BoundedPaths.kernel E dual t (some n) (some i) =
      ∑' m, UniformSpectralExpansion.poissonCoefficient E t m *
        DetStructures.matrixPower (holding E dual) m (some n) (some i) := by
  rw [BoundedPaths.kernel, DetStructures.poissonEvolution_eq_tsum_weights]
  apply tsum_congr
  intro m
  dsimp [UniformSpectralExpansion.poissonCoefficient]
  ring

private theorem poissonCoefficient_nonneg (E : Environment) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    0 ≤ UniformSpectralExpansion.poissonCoefficient E t m := by
  unfold UniformSpectralExpansion.poissonCoefficient
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (mul_nonneg E.clock_pos.le ht) _))
    (Nat.cast_nonneg _)

/-- A fixed live target receives vanishing actual transition mass from
starting sites tending to infinity. Tannery's theorem is applied to the
actual Poisson series, dominated by its summable nonnegative clock weights. -/
theorem tendsto_kernel (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (i : ℕ) :
    Tendsto (fun n : ℕ => BoundedPaths.kernel E dual t (some n) (some i)) atTop (𝓝 0) := by
  have hc : Summable (UniformSpectralExpansion.poissonCoefficient E t) := by
    change Summable (fun m : ℕ => Real.exp (-(E.clock*t)) * (E.clock*t)^m / (m.factorial : ℝ))
    simpa only [one_pow, mul_one] using
      (SpectralTransition.poisson_power_hasSum (E.clock*t) 1).summable
  have hpoint (m : ℕ) : Tendsto (fun n : ℕ =>
      UniformSpectralExpansion.poissonCoefficient E t m *
        DetStructures.matrixPower (holding E dual) m (some n) (some i)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      ((tendsto_matrixPower E dual m i).const_mul (UniformSpectralExpansion.poissonCoefficient E t m))
  have h := tendsto_tsum_of_dominated_convergence hc
    (f := fun n m => UniformSpectralExpansion.poissonCoefficient E t m *
      DetStructures.matrixPower (holding E dual) m (some n) (some i)) (g := fun _ => (0 : ℝ))
    hpoint
    (Filter.Eventually.of_forall fun n m => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (poissonCoefficient_nonneg E ht m)
        ((DetStructures.matrixPower_countingProbability (holding_countingProbability E dual) m (some n)).1 (some i)))]
      exact mul_le_of_le_one_right (poissonCoefficient_nonneg E ht m)
        (DetStructures.countingProbability_le_one
          (DetStructures.matrixPower_countingProbability (holding_countingProbability E dual) m (some n)) (some i)))
  simpa only [kernel_eq_tsum, tsum_zero] using h

/-- The same decay for the literal finite-box source transition, through its
checked equality with the constructed kernel. -/
theorem tendsto_transition (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (i : ℕ) :
    Tendsto (fun n : ℕ => transition E.rates dual t (liveSite E n) (liveSite E i)) atTop (𝓝 0) := by
  simpa only [transition_eq_kernel E dual t ht] using tendsto_kernel E dual t ht i

theorem integrable_raw_coefficient (E : Environment) (dual : Bool) (t : ℝ) (p : Polynomial ℝ) (n : ℕ) :
    Integrable (fun u => (Q E.rates dual n).eval u * Real.exp (-t*u) * p.eval u)
      (BoundedSpectralMeasure.activeMeasure E dual) :=
  (SpectralCoefficients.integrable_moment E dual t p n).congr
    (Filter.Eventually.of_forall fun u => by dsimp only; ring)

/-- Raw recurrence-polynomial Fourier coefficients decay for a recurrence
polynomial times the actual spectral exponential. -/
theorem tendsto_raw_Q_coefficient (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (i : ℕ) :
    Tendsto (fun n : ℕ => ∫ u, (Q E.rates dual n).eval u * Real.exp (-t*u) *
      (Q E.rates dual i).eval u ∂BoundedSpectralMeasure.activeMeasure E dual) atTop (𝓝 0) := by
  have he (n : ℕ) : (∫ u, (Q E.rates dual n).eval u * Real.exp (-t*u) *
      (Q E.rates dual i).eval u ∂BoundedSpectralMeasure.activeMeasure E dual) =
      transition E.rates dual t (liveSite E n) (liveSite E i) / weight (activeRates E.rates dual) i := by
    rw [BoundedSpectralMeasure.transition_eq_integral E dual t ht]
    have hw : weight (activeRates E.rates dual) i ≠ 0 :=
      ne_of_gt (SpectralTransition.active_weight_pos E dual i)
    rw [mul_div_cancel_left₀ _ hw]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => by dsimp only; ring
  apply (tendsto_congr he).2
  simpa only [zero_div] using (tendsto_transition E dual t ht i).div_const (weight (activeRates E.rates dual) i)

/-- Actual raw spectral coefficient decay for every real polynomial and both
parities. Finite expansion in the genuine recurrence basis supplies all
inputs; no decay assumption or abstract completeness package is present. -/
theorem tendsto_raw_coefficient (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) :
    Tendsto (fun n : ℕ => ∫ u, (Q E.rates dual n).eval u * Real.exp (-t*u) * p.eval u
      ∂BoundedSpectralMeasure.activeMeasure E dual) atTop (𝓝 0) := by
  have hp : p ∈ Submodule.span ℝ (Set.range (PolynomialBasis.basis E.rates E.positive dual)) := by
    rw [(PolynomialBasis.basis E.rates E.positive dual).span_eq]
    trivial
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i,rfl⟩ := hq
    simpa only [PolynomialBasis.basis_apply] using tendsto_raw_Q_coefficient E dual t ht i
  | zero => simpa only [eval_zero, mul_zero, integral_zero] using (tendsto_const_nhds (x := (0 : ℝ)))
  | add p q hp hq ihp ihq =>
    have he (n : ℕ) : (∫ u, (Q E.rates dual n).eval u * Real.exp (-t*u) * (p+q).eval u
        ∂BoundedSpectralMeasure.activeMeasure E dual) =
        (∫ u, (Q E.rates dual n).eval u * Real.exp (-t*u) * p.eval u
          ∂BoundedSpectralMeasure.activeMeasure E dual) +
        ∫ u, (Q E.rates dual n).eval u * Real.exp (-t*u) * q.eval u
          ∂BoundedSpectralMeasure.activeMeasure E dual := by
      simp only [eval_add, mul_add]
      exact integral_add (integrable_raw_coefficient E dual t p n) (integrable_raw_coefficient E dual t q n)
    apply (tendsto_congr he).2
    simpa only [add_zero] using ihp.add ihq
  | smul a p hp ih =>
    have he (n : ℕ) : (∫ u, (Q E.rates dual n).eval u * Real.exp (-t*u) * (a • p).eval u
        ∂BoundedSpectralMeasure.activeMeasure E dual) =
        a * ∫ u, (Q E.rates dual n).eval u * Real.exp (-t*u) * p.eval u
          ∂BoundedSpectralMeasure.activeMeasure E dual := by
      simp only [eval_smul, smul_eq_mul]
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun u => by dsimp only; ring
    apply (tendsto_congr he).2
    simpa only [mul_zero] using ih.const_mul a

/-- Original canonical-measure specialization supplying the exact vanishing
coefficient hypothesis in corrected Proposition 6.3(4). -/
theorem tendsto_raw_original_coefficient (E : Environment) (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) :
    Tendsto (fun n : ℕ => ∫ u, (Q E.rates false n).eval u * Real.exp (-t*u) * p.eval u
      ∂BoundedSpectralMeasure.measure E) atTop (𝓝 0) :=
  tendsto_raw_coefficient E false t ht p

end KM.SpectralCoefficientDecay
