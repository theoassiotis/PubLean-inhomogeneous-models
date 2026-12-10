module

public import KM.NaturalSpectralApproximationTransition
public import KM.ConcreteSpectralTails
public import KM.Graphical.NaturalProperFlow

/-! The natural half-line inputs for the ordered spectral tails in §6.
Conservativity supplies the original expansion at zero. The one-particle
Siegmund lower CDF and the actual killed-dual endpoint tail control original
coefficients from starting sites tending to infinity. Compact support is not
needed for either argument. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory Polynomial Set
open scoped ENNReal Topology BigOperators
namespace KM.NaturalSpectralExpansion
open HalfLineChambers ConcreteSpectralTails

/-- The spectral coefficient with the actual weight and measure at the
chosen parity. The dual measure is the prescribed density of the original. -/
def coefficient (R : Rates) (w : Measure ℝ) (dual : Bool) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x, (weight (activeRates R dual) k * (Q R dual k).eval x) * f x
    ∂(if dual then dualSpectralMeasure R w else w)

/-- On the nonnegative spectral support, the exp-polynomial square is
bounded by the polynomial square. In particular atoms at zero contribute
their actual value to the integral. -/
theorem testFunction_memLp_two {R : Rates} (hR : PositiveRates R) {w : Measure ℝ}
    (hw : SpectralMeasureSpec R w) (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) :
    MemLp (testFunction t p) 2 w := by
  apply (memLp_two_iff_integrable_sq (testFunction_continuous t p).aestronglyMeasurable).2
  have hp : Integrable (fun x => p.eval x ^ 2) w :=
    (memLp_two_iff_integrable_sq p.continuous.aestronglyMeasurable).mp
      (memLp_two_polynomial_of_spectralMeasureSpec hR hw p)
  apply hp.mono' ((testFunction_continuous t p).pow 2).aestronglyMeasurable
  filter_upwards [hw.ae_nonneg] with x hx
  have he : Real.exp (-t*x) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hx)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    testFunction t p x ^ 2 = Real.exp (-t*x)^2 * p.eval x ^ 2 := mul_pow _ _ 2
    _ ≤ 1 ^ 2 * p.eval x ^ 2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le he 2) (sq_nonneg _)
    _ = p.eval x ^ 2 := by simp

theorem integrable_weighted_coefficient {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    {f : ℝ → ℝ} (hf : MemLp f 2 w) (dual : Bool) (k : ℕ) :
    Integrable (fun x => (weight (activeRates R dual) k * (Q R dual k).eval x) * f x)
      (if dual then dualSpectralMeasure R w else w) := by
  cases dual
  · exact ((integrable_polynomial_mul_of_memLp_two hR hw hf (Q R false k)).const_mul
      (weight R k)).congr (Eventually.of_forall fun x => (mul_assoc _ _ _).symm)
  · exact integrable_weighted_Q_true_mul_dual_of_memLp_two hR hL hw hf k

/-- A natural original chain started arbitrarily far to the right has
vanishing transition mass at any fixed live endpoint and fixed time. The
actual killed-dual upper tail includes the wall convention. -/
theorem original_transition_from_far_tendsto_zero (R : Rates) (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) (t : ℝ) (ht : 0 ≤ t) (i : ℕ) :
    Tendsto (fun k => transition R false t (natSite R hL k) (natSite R hL i)) atTop (𝓝 0) := by
  have hN : NaturalHalfLine R := by simpa only [hL] using hA.2
  have htail : Tendsto (fun k : ℕ => Graphical.law (dualRates R)
      {ω | (k : ℤ) ≤ Graphical.InfiniteFlow.flow (dualRates R) 0 t i ω}) atTop (𝓝 0) :=
    Graphical.NaturalProperFlow.upper_tail_tendsto_zero (Graphical.law (dualRates R))
      (Graphical.InfiniteFlow.flow (dualRates R) 0 t i)
      (Graphical.InfiniteFlow.flow_measurable (dualRates R) 0 t i)
  have hmass : Tendsto (fun k => transitionMass R false t (natSite R hL k) (natSite R hL i))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail (fun _ => zero_le)
    intro k
    change transitionMass R false t (natSite R hL k) (natSite R hL i) ≤ Graphical.law (dualRates R)
      {ω | (k : ℤ) ≤ Graphical.InfiniteFlow.flow (dualRates R) 0 t i ω}
    rw [← Graphical.NaturalSiegmundDuality.probability_duality R hA.1 hL hN t ht k i]
    simp only [natSite]
    rw [← Graphical.NaturalGraphicalStabilization.flow_endpoint_eq_transitionMass R hA.1 hL hN t ht k i]
    exact measure_mono (fun ω (hω : Graphical.InfiniteFlow.flow R 0 t k ω = (i : ℤ)) => hω.le)
  change Tendsto (ENNReal.toReal ∘ fun k => transitionMass R false t (natSite R hL k) (natSite R hL i))
    atTop (𝓝 0)
  simpa only [ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hmass

private def rawOriginalCoefficient (R : Rates) (w : Measure ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x, (Q R false k).eval x * f x ∂w

private theorem original_coefficient_eq_weight_mul (R : Rates) (w : Measure ℝ)
    (f : ℝ → ℝ) (k : ℕ) :
    coefficient R w false f k = weight R k * rawOriginalCoefficient R w f k := by
  unfold coefficient rawOriginalCoefficient
  simp only [activeRates, Bool.false_eq_true, ite_false, ← integral_const_mul, mul_assoc]

private theorem coefficient_add {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (p q : Polynomial ℝ) (k : ℕ) :
    coefficient R w dual (testFunction t (p+q)) k =
      coefficient R w dual (testFunction t p) k + coefficient R w dual (testFunction t q) k := by
  simp only [coefficient, testFunction, eval_add, mul_add]
  exact integral_add (integrable_weighted_coefficient hR hL hw (testFunction_memLp_two hR hw t ht p) dual k)
    (integrable_weighted_coefficient hR hL hw (testFunction_memLp_two hR hw t ht q) dual k)

private theorem coefficient_smul (R : Rates) (w : Measure ℝ) (dual : Bool)
    (t a : ℝ) (p : Polynomial ℝ) (k : ℕ) :
    coefficient R w dual (testFunction t (a • p)) k = a * coefficient R w dual (testFunction t p) k := by
  rw [coefficient, coefficient, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [testFunction, eval_smul, smul_eq_mul]; ring

private theorem coefficient_eq_transition (R : Rates) (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (i k : ℕ) :
    coefficient R w dual (testFunction t (Q R dual i)) k =
      transition R dual t (natSite R hL i) (natSite R hL k) := by
  rw [NaturalSpectralApproximation.transition_eq_integral hL hA hw dual t ht i k,
    coefficient, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [testFunction]; ring

private theorem rawOriginalCoefficient_add {R : Rates} (hR : PositiveRates R)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (t : ℝ) (ht : 0 ≤ t)
    (p q : Polynomial ℝ) (k : ℕ) :
    rawOriginalCoefficient R w (testFunction t (p+q)) k =
      rawOriginalCoefficient R w (testFunction t p) k + rawOriginalCoefficient R w (testFunction t q) k := by
  simp only [rawOriginalCoefficient, testFunction, eval_add, mul_add]
  exact integral_add
    (integrable_polynomial_mul_of_memLp_two hR hw (testFunction_memLp_two hR hw t ht p) (Q R false k))
    (integrable_polynomial_mul_of_memLp_two hR hw (testFunction_memLp_two hR hw t ht q) (Q R false k))

private theorem rawOriginalCoefficient_smul (R : Rates) (w : Measure ℝ)
    (t a : ℝ) (p : Polynomial ℝ) (k : ℕ) :
    rawOriginalCoefficient R w (testFunction t (a • p)) k = a * rawOriginalCoefficient R w (testFunction t p) k := by
  rw [rawOriginalCoefficient, rawOriginalCoefficient, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [testFunction, eval_smul, smul_eq_mul]; ring

private theorem rawOriginalCoefficient_eq_transition_div (R : Rates) (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (i k : ℕ) :
    rawOriginalCoefficient R w (testFunction t (Q R false i)) k =
      transition R false t (natSite R hL k) (natSite R hL i) / weight R i := by
  rw [← coefficient_eq_transition R hL hA hw false t ht k i,
    original_coefficient_eq_weight_mul, mul_div_cancel_left₀ _ (hA.1.weight_nat_pos i).ne']
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [testFunction]; ring

private theorem original_expansion_and_raw_decay (R : Rates) (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) :
    HasSum (fun k => coefficient R w false (testFunction t p) k) (p.eval 0) ∧
    Tendsto (fun k => rawOriginalCoefficient R w (testFunction t p) k) atTop (𝓝 0) := by
  have hN : NaturalHalfLine R := by simpa only [hL] using hA.2
  have hp : p ∈ Submodule.span ℝ (range (PolynomialBasis.basis R hA.1 false)) := by
    rw [(PolynomialBasis.basis R hA.1 false).span_eq]
    trivial
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i,rfl⟩ := hq
    simp only [PolynomialBasis.basis_apply]
    refine ⟨?_,?_⟩
    · have hs := (RateRowSubMarkov.halfLineSiteEquiv R hL).hasSum_iff.mpr
        (MinimalConservativity.transition_hasSum hA.1 hL hN t ht (natSite R hL i))
      simp only [coefficient_eq_transition R hL hA hw false t ht i, Q_false_eval_zero hA.1 hL]
      change HasSum (transition R false t (natSite R hL i) ∘
        (RateRowSubMarkov.halfLineSiteEquiv R hL)) 1
      exact hs
    · simp_rw [rawOriginalCoefficient_eq_transition_div R hL hA hw t ht i]
      simpa only [zero_div] using
        (original_transition_from_far_tendsto_zero R hL hA t ht i).div_const (weight R i)
  | zero => simp [coefficient, rawOriginalCoefficient, testFunction]
  | add p q hp hq ihp ihq =>
    refine ⟨?_,?_⟩
    · simpa only [eval_add, coefficient_add hA.1 hL hw false t ht] using ihp.1.add ihq.1
    · simpa only [rawOriginalCoefficient_add hA.1 hw t ht, add_zero] using ihp.2.add ihq.2
  | smul a p hp ih =>
    refine ⟨?_,?_⟩
    · simpa only [eval_smul, smul_eq_mul, coefficient_smul] using ih.1.mul_left a
    · simpa only [rawOriginalCoefficient_smul, mul_zero] using ih.2.const_mul a

/-- The actual original coefficient series is summable at zero with value
f(0). Its basis terms are exactly the rows of the conservative original
semigroup. This also gives the virtual-row sum used by §8. -/
theorem original_coefficient_hasSum (R : Rates) (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) :
    HasSum (coefficient R w false (testFunction t p)) (testFunction t p 0) := by
  simpa only [testFunction, mul_zero, Real.exp_zero, one_mul] using
    (original_expansion_and_raw_decay R hL hA hw t ht p).1

/-- The literal one-particle orthogonal expansion, evaluated at zero. -/
theorem original_expansion_zero (R : Rates) (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) :
    HasSum (fun k => coefficient R w false (testFunction t p) k * (Q R false k).eval 0)
      (testFunction t p 0) := by
  simpa only [Q_false_eval_zero hA.1 hL, mul_one] using original_coefficient_hasSum R hL hA hw t ht p

/-- The raw original coefficient required by corrected Proposition 6.3(4)
vanishes for every fixed exponential-polynomial test. -/
theorem raw_original_coefficient_tendsto_zero (R : Rates) (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) :
    Tendsto (fun k => ∫ x, (Q R false k).eval x * testFunction t p x ∂w) atTop (𝓝 0) :=
  (original_expansion_and_raw_decay R hL hA hw t ht p).2

/-- For this test class the weighted coefficients are absolutely summable
in either parity. Each recurrence-basis term is a genuine sub-Markov row. -/
theorem coefficient_summable (R : Rates) (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) :
    Summable (fun k => coefficient R w dual (testFunction t p) k) := by
  have hp : p ∈ Submodule.span ℝ (range (PolynomialBasis.basis R hA.1 dual)) := by
    rw [(PolynomialBasis.basis R hA.1 dual).span_eq]
    trivial
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i,rfl⟩ := hq
    have hs := (RateRowSubMarkov.halfLineSiteEquiv R hL).summable_iff.mpr
      (MinimalRealSemigroup.transition_summable hA.1 hL dual t ht (natSite R hL i))
    simp only [PolynomialBasis.basis_apply, coefficient_eq_transition R hL hA hw dual t ht i]
    change Summable (transition R dual t (natSite R hL i) ∘ (RateRowSubMarkov.halfLineSiteEquiv R hL))
    exact hs
  | zero => simp [coefficient, testFunction]
  | add p q hp hq ihp ihq =>
    simpa only [coefficient_add hA.1 hL hw dual t ht] using ihp.add ihq
  | smul a p hp ih => simpa only [coefficient_smul] using ih.mul_left a

/-- Proposition 6.3(3) for every original source spectral measure and
the actual exponential-polynomial test class. -/
theorem original_ordered_tail (R : Rates) (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (n : ℕ) :
    Tendsto (fun m => ∑ k ∈ Finset.Ico (n+1) m, coefficient R w false (testFunction t p) k) atTop
      (𝓝 (∫ x, (Q R true n).eval x * (testFunction t p 0 - testFunction t p x) ∂w)) :=
  tendsto_ordered_original_spectral_tail hA.1 hL hw (testFunction_memLp_two hA.1 hw t ht p)
    (original_expansion_zero R hL hA hw t ht p).tendsto_sum_nat n

/-- Corrected Proposition 6.3(4). The right-hand polynomial is original;
the left-hand coefficients use the actual x/λ(0) dual density. -/
theorem dual_ordered_tail (R : Rates) (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (n : ℕ) :
    Tendsto (fun m => ∑ k ∈ Finset.Ico n m, coefficient R w true (testFunction t p) k) atTop
      (𝓝 (∫ x, (Q R false n).eval x * testFunction t p x ∂w)) :=
  tendsto_ordered_dual_spectral_tail hA.1 hL hw (testFunction_memLp_two hA.1 hw t ht p)
    (raw_original_coefficient_tendsto_zero R hL hA hw t ht p) n

#print axioms original_transition_from_far_tendsto_zero
#print axioms original_expansion_zero
#print axioms coefficient_summable
#print axioms original_ordered_tail
#print axioms dual_ordered_tail
end KM.NaturalSpectralExpansion
