module

public import KM.SpectralBounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The conditional dual spectral transformation in arXiv:1709.10444v2 §6.
The input is an actual measure satisfying `SpectralMeasureSpec`; no existence
or determinacy statement is assumed or proved. -/
@[expose] public section
noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators ENNReal
namespace KM

theorem Q_true_eval_weighted_sum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : ℝ) :
    (Q R true n).eval x =
      ∑ k ∈ Finset.range (n + 1), weight R k * (Q R false k).eval x := by
  rw [← Q_weighted_sum hR hL n]
  simp [Polynomial.eval_finsetSum]

theorem integrable_Q_true_mul_Q_false {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (i k : ℕ) :
    Integrable (fun x => (Q R true i).eval x * (Q R false k).eval x) w := by
  have hs : Integrable (fun x => ∑ l ∈ Finset.range (i + 1),
      weight R l * ((Q R false l).eval x * (Q R false k).eval x)) w :=
    integrable_finsetSum _ (fun l _ => ((hw.2.2 l k).1).const_mul _)
  exact hs.congr (Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [Q_true_eval_weighted_sum hR hL]
    simp only [Finset.sum_mul, mul_assoc])

theorem integral_Q_true_mul_Q_false {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (i k : ℕ) :
    (∫ x, (Q R true i).eval x * (Q R false k).eval x ∂w) =
      if k ≤ i then 1 else 0 := by
  simp_rw [Q_true_eval_weighted_sum hR hL, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun l _ => ((hw.2.2 l k).1).const_mul _)]
  simp_rw [integral_const_mul, fun l => (hw.2.2 l k).2]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  by_cases hk : k ≤ i
  · simp [hk, show k < i + 1 by omega, ne_of_gt (hR.weight_nat_pos k)]
  · simp [hk, show ¬ k < i + 1 by omega]

/-- The increment identity expresses every x-weighted dual product in the
finite span of mixed original/dual products. -/
theorem x_mul_Q_true_product {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (i j : ℕ) (x : ℝ) :
    x * ((Q R true i).eval x * (Q R true j).eval x) =
      (R.birth j * weight R j) *
        ((Q R true i).eval x * (Q R false j).eval x -
          (Q R true i).eval x * (Q R false (j + 1)).eval x) := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval x) (Q_dual_increment hR hL j)
  simp only [eval_mul, eval_neg, eval_X, eval_C, eval_sub] at h
  linear_combination -(Q R true i).eval x * h

theorem integrable_x_mul_Q_true_product {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (i j : ℕ) :
    Integrable (fun x => x * ((Q R true i).eval x * (Q R true j).eval x)) w := by
  exact (((integrable_Q_true_mul_Q_false hR hL hw i j).sub
    (integrable_Q_true_mul_Q_false hR hL hw i (j + 1))).const_mul
      (R.birth j * weight R j)).congr (Filter.Eventually.of_forall fun x =>
        (x_mul_Q_true_product hR hL i j x).symm)

theorem integral_x_mul_Q_true_product {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (i j : ℕ) :
    (∫ x, x * ((Q R true i).eval x * (Q R true j).eval x) ∂w) =
      if i = j then R.birth j * weight R j else 0 := by
  simp_rw [x_mul_Q_true_product hR hL]
  rw [integral_const_mul, integral_sub
    (integrable_Q_true_mul_Q_false hR hL hw i j)
    (integrable_Q_true_mul_Q_false hR hL hw i (j + 1)),
    integral_Q_true_mul_Q_false hR hL hw,
    integral_Q_true_mul_Q_false hR hL hw]
  split_ifs <;> first | omega | simp_all

/-- The original spectral specification puts its measure on the nonnegative
half-line. -/
theorem SpectralMeasureSpec.ae_nonneg {R : Rates} {w : Measure ℝ}
    (hw : SpectralMeasureSpec R w) : ∀ᵐ x ∂w, 0 ≤ x := by
  rw [ae_iff]
  simpa only [not_le, Set.Iio_def] using hw.2.1

theorem integrable_dualSpectralMeasure_iff {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hw : SpectralMeasureSpec R w) (f : ℝ → ℝ) :
    Integrable f (dualSpectralMeasure R w) ↔
      Integrable (fun x => (x / R.birth 0) * f x) w := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x / R.birth 0)) :=
    (measurable_id.div_const (R.birth 0)).ennreal_ofReal
  rw [dualSpectralMeasure, integrable_withDensity_iff_integrable_smul'
    hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [hw.ae_nonneg] with x hx
  simp only [ENNReal.toReal_ofReal (div_nonneg hx (show 0 ≤ R.birth 0 by simpa using (hR.birth_nat_pos 0).le)), smul_eq_mul]

theorem integral_dualSpectralMeasure {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hw : SpectralMeasureSpec R w) (f : ℝ → ℝ) :
    (∫ x, f x ∂dualSpectralMeasure R w) =
      ∫ x, (x / R.birth 0) * f x ∂w := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x / R.birth 0)) :=
    (measurable_id.div_const (R.birth 0)).ennreal_ofReal
  rw [dualSpectralMeasure, integral_withDensity_eq_integral_toReal_smul
    hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hw.ae_nonneg] with x hx
  simp only [ENNReal.toReal_ofReal (div_nonneg hx (show 0 ≤ R.birth 0 by simpa using (hR.birth_nat_pos 0).le)), smul_eq_mul]

/-- Multiplying by the actual density preserves integrability of every dual
polynomial product; the original mixed moments supply the needed bound. -/
theorem integrable_Q_true_product_dualSpectralMeasure {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (i j : ℕ) :
    Integrable (fun x => (Q R true i).eval x * (Q R true j).eval x)
      (dualSpectralMeasure R w) := by
  rw [integrable_dualSpectralMeasure_iff hR hw]
  exact ((integrable_x_mul_Q_true_product hR hL hw i j).div_const
    (R.birth 0)).congr (Filter.Eventually.of_forall fun x => by dsimp only; ring)

theorem integral_Q_true_product_dualSpectralMeasure {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (i j : ℕ) :
    (∫ x, (Q R true i).eval x * (Q R true j).eval x ∂dualSpectralMeasure R w) =
      if i = j then (dualWeight R j)⁻¹ else 0 := by
  rw [integral_dualSpectralMeasure hR hw]
  have he : (fun x => (x / R.birth 0) *
      ((Q R true i).eval x * (Q R true j).eval x)) =
      (fun x => (x * ((Q R true i).eval x * (Q R true j).eval x)) / R.birth 0) := by
    funext x; ring
  rw [he, integral_div, integral_x_mul_Q_true_product hR hL hw]
  split_ifs with hij
  · have h := dualWeight_birth_weight_nat hR j
    have hzero : R.birth 0 ≠ 0 := by simpa using ne_of_gt (hR.birth_nat_pos 0)
    have hdual := ne_of_gt (hR.dualWeight_nat_pos j)
    apply (div_eq_iff hzero).mpr
    field_simp
    simpa only [Nat.cast_zero, mul_comm, mul_left_comm, mul_assoc] using h
  · simp

/-- The density cannot enlarge the topological support. -/
theorem dualSpectralMeasure_support_subset (R : Rates) (w : Measure ℝ) :
    (dualSpectralMeasure R w).support ⊆ w.support :=
  (withDensity_absolutelyContinuous _ _).support_mono

theorem isCompact_support_dualSpectralMeasure (R : Rates) (w : Measure ℝ)
    (hc : IsCompact w.support) : IsCompact (dualSpectralMeasure R w).support :=
  hc.of_isClosed_subset (dualSpectralMeasure R w).isClosed_support
    (dualSpectralMeasure_support_subset R w)

/-- The atom at the origin is removed, even if the input measure has one. -/
theorem dualSpectralMeasure_singleton_zero (R : Rates) (w : Measure ℝ) :
    dualSpectralMeasure R w {0} = 0 := by
  rw [dualSpectralMeasure, withDensity_apply _ (measurableSet_singleton 0)]
  simp

/-- Orthogonality at n=0 supplies the first moment needed to normalize the
dual density. -/
theorem integral_id_of_spectralMeasureSpec {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) : (∫ x, x ∂w) = R.birth 0 := by
  simpa only [Q_zero, eval_one, mul_one, weight_zero, Nat.cast_zero, ite_true] using
    integral_x_mul_Q_true_product hR hL hw 0 0

theorem integrable_id_of_spectralMeasureSpec {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) : Integrable (fun x : ℝ => x) w := by
  simpa only [Q_zero, eval_one, mul_one] using
    integrable_x_mul_Q_true_product hR hL hw 0 0

theorem isProbabilityMeasure_dualSpectralMeasure {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) : IsProbabilityMeasure (dualSpectralMeasure R w) := by
  constructor
  change w.withDensity (fun x => ENNReal.ofReal (x / R.birth 0)) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_id_of_spectralMeasureSpec hR hL hw).div_const (R.birth 0)) (by
        filter_upwards [hw.ae_nonneg] with x hx
        exact div_nonneg hx (show 0 ≤ R.birth 0 by simpa using (hR.birth_nat_pos 0).le)),
    integral_div, integral_id_of_spectralMeasureSpec hR hL hw]
  simp [show R.birth 0 ≠ 0 by simpa using ne_of_gt (hR.birth_nat_pos 0)]

/-- The actual x/λ(0)-density measure is the probability orthogonality
measure for the killed dual, conditional only on the original spectral
specification. No compact-support hypothesis is needed. -/
theorem spectralMeasureSpec_dualSpectralMeasure {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) :
    SpectralMeasureSpec (dualRates R) (dualSpectralMeasure R w) := by
  refine ⟨isProbabilityMeasure_dualSpectralMeasure hR hL hw,
    withDensity_absolutelyContinuous _ _ hw.2.1, ?_⟩
  intro i j
  exact ⟨integrable_Q_true_product_dualSpectralMeasure hR hL hw i j,
    integral_Q_true_product_dualSpectralMeasure hR hL hw i j⟩

/-- A contour radius enclosing the original support also encloses the dual
support. -/
theorem GoodRadius.dualSpectralMeasure {R : Rates} {w : Measure ℝ} {r : ℝ}
    (hr : GoodRadius w r) : GoodRadius (dualSpectralMeasure R w) r :=
  ⟨hr.1, fun x hx => hr.2 x (dualSpectralMeasure_support_subset R w hx)⟩

end KM
