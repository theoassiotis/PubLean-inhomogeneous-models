module

public import KM.ScalingStatements
public import KM.SpectralEvolutionPolynomial
public import KM.PackedPolynomial
public import KM.KernelGauge

                                                                          
                                                                            
                                                                         
                                 
@[expose] public section
noncomputable section
open MeasureTheory Polynomial
namespace KM.ScalingLimit

/-- Lower spectral tail with half weight at the threshold. -/
def particleWeight (α x : ℝ) : ℝ :=
  if x < α then 1 else if x = α then 1/2 else 0

theorem particleWeight_eq_one_sub (α x : ℝ) :
    particleWeight α x = 1 - saddleWeight α x := by
  rcases lt_trichotomy x α with h | rfl | h
  · simp [particleWeight, h]
  · norm_num [particleWeight]
  · simp [particleWeight, h.ne', not_lt_of_ge h.le, saddleWeight_of_gt h]

/-- The diagonal conjugation giving the positive-leading convention. -/
def orthonormalGauge (R : Rates) (l : Level) (i : ℕ) : ℝ :=
  (-1 : ℝ)^i * Real.sqrt (weight (activeRates R l.isDual) i)

theorem orthonormalGauge_sq (R : Rates) (hR : PositiveRates R) (l : Level) (i : ℕ) :
    orthonormalGauge R l i ^ 2 = weight (activeRates R l.isDual) i := by
  rw [orthonormalGauge, mul_pow, ← pow_mul, Nat.mul_comm i 2, pow_mul]
  norm_num [Real.sq_sqrt (SpectralEvolution.active_weight_pos R hR l.isDual i).le]

theorem orthonormalGauge_ne_zero (R : Rates) (hR : PositiveRates R) (l : Level) (i : ℕ) :
    orthonormalGauge R l i ≠ 0 := by
  intro h
  have hw := orthonormalGauge_sq R hR l i
  rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hw
  exact (SpectralEvolution.active_weight_pos R hR l.isDual i).ne hw

/-- The row polynomial (P_i^*=(-1)^i\sqrt{\varpi_i}\,q_i\). -/
def orthonormalPolynomial (R : Rates) (l : Level) (i : ℕ) : Polynomial ℝ :=
  C (orthonormalGauge R l i) * Q R l.isDual i

theorem orthonormalPolynomial_degree (R : Rates) (hR : PositiveRates R) (l : Level) (i : ℕ) :
    (orthonormalPolynomial R l i).degree = i := by
  rw [orthonormalPolynomial, degree_mul, degree_C (orthonormalGauge_ne_zero R hR l i),
    PolynomialBasis.Q_degree R hR l.isDual i, zero_add]

theorem orthonormalPolynomial_leadingCoeff_pos
    (R : Rates) (hR : PositiveRates R) (l : Level) (i : ℕ) :
    0 < (orthonormalPolynomial R l i).leadingCoeff := by
  rw [orthonormalPolynomial, leadingCoeff_mul, leadingCoeff_C,
    PackedPolynomial.Q_leadingCoeff R hR l.isDual i, orthonormalGauge]
  rw [mul_mul_mul_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  refine mul_pos (Real.sqrt_pos.2 (SpectralEvolution.active_weight_pos R hR l.isDual i)) ?_
  refine Finset.prod_pos fun j _ => inv_pos.2 ?_
  cases l
  · exact hR.birth_nat_pos j
  · exact hR.death_nat_succ_pos j

private theorem rowSpectralSpec {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine) (hw : SpectralMeasureSpec R w)
    (l : Level) :
    SpectralMeasureSpec (activeRates R l.isDual) (rowMeasure R w l) := by
  cases l
  · exact hw
  · exact spectralMeasureSpec_dualSpectralMeasure hR hL hw

private theorem Q_active_false (R : Rates) (d : Bool) (i : ℕ) :
    Q (activeRates R d) false i = Q R d i := by cases d <;> rfl

/-- The normalized polynomial products are integrable under the actual
row spectral measure, including the source density for the dual row. -/
theorem orthonormalPolynomial_integrable {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine) (hw : SpectralMeasureSpec R w)
    (l : Level) (i j : ℕ) :
    Integrable (fun x => (orthonormalPolynomial R l i).eval x *
      (orthonormalPolynomial R l j).eval x) (rowMeasure R w l) := by
  have h := ((rowSpectralSpec hR hL hw l).2.2 i j).1
  simp only [Q_active_false] at h
  convert h.const_mul (orthonormalGauge R l i * orthonormalGauge R l j) using 1
  ext x
  simp only [orthonormalPolynomial, eval_mul, eval_C]
  ring

/-- Literal orthonormality with respect to the measure for the chosen row. -/
theorem orthonormalPolynomial_orthogonality {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine) (hw : SpectralMeasureSpec R w)
    (l : Level) (i j : ℕ) :
    (∫ x, (orthonormalPolynomial R l i).eval x * (orthonormalPolynomial R l j).eval x
      ∂rowMeasure R w l) = if i = j then 1 else 0 := by
  have h := ((rowSpectralSpec hR hL hw l).2.2 i j).2
  simp only [Q_active_false] at h
  have heq : (∫ x, (orthonormalPolynomial R l i).eval x *
      (orthonormalPolynomial R l j).eval x ∂rowMeasure R w l) =
      (orthonormalGauge R l i * orthonormalGauge R l j) *
        ∫ x, (Q R l.isDual i).eval x * (Q R l.isDual j).eval x ∂rowMeasure R w l := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simp only [orthonormalPolynomial, eval_mul, eval_C]
      ring
  rw [heq, h]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    rw [← pow_two, orthonormalGauge_sq R hR l i, mul_inv_cancel₀]
    exact (SpectralEvolution.active_weight_pos R hR l.isDual i).ne'
  · simp [hij]

/-- The occupied-site kernel in the positive-leading orthonormal basis. -/
def singleLevelParticleKernel (R : Rates) (w : Measure ℝ) (α : ℝ) (l : Level)
    (i j : ℕ) : ℝ :=
  ∫ x, (orthonormalPolynomial R l i).eval x * (orthonormalPolynomial R l j).eval x *
    particleWeight α x ∂rowMeasure R w l

/-- The upper-tail kernel for holes, with half of any threshold atom. -/
def singleLevelHoleKernel (R : Rates) (w : Measure ℝ) (α : ℝ) (l : Level)
    (i j : ℕ) : ℝ :=
  ∫ x, (orthonormalPolynomial R l i).eval x * (orthonormalPolynomial R l j).eval x *
    saddleWeight α x ∂rowMeasure R w l

private theorem polyValue_real (R : Rates) (d : Bool) (i : ℕ) (x : ℝ) :
    polyValue R d i (x : ℂ) = (((Q R d i).eval x : ℝ) : ℂ) :=
  Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) x

private theorem active_weight_eq (R : Rates) (l : Level) (i : ℕ) :
    (if l.isDual then dualWeight R i else weight R i) = weight (activeRates R l.isDual) i := by
  cases l <;> rfl

/-- The equal-level restriction of (105), converted to the source
orthonormal basis by its nonzero diagonal conjugation. -/
theorem singleLevelParticleKernel_eq_gauge (R : Rates) (hR : PositiveRates R)
    (w : Measure ℝ) (α : ℝ) (l : Level) (i j : ℕ) :
    (singleLevelParticleKernel R w α l i j : ℂ) =
      ((orthonormalGauge R l i : ℂ)⁻¹ * correctedKernel R w α (l, i) (l, j)) *
        (orthonormalGauge R l j : ℂ) := by
  have hn : (orthonormalGauge R l i : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (orthonormalGauge_ne_zero R hR l i)
  have hs : (orthonormalGauge R l i : ℂ)^2 = (weight (activeRates R l.isDual) i : ℂ) := by
    exact_mod_cast orthonormalGauge_sq R hR l i
  rw [singleLevelParticleKernel, ← integral_complex_ofReal]
  simp only [correctedKernel, le_refl, ite_true, sub_self, zpow_zero, mul_one,
    barP, tildeP, polyValue_real, ← apply_ite Complex.ofReal, active_weight_eq,
    ← integral_const_mul, ← integral_mul_const]
  congr 1
  ext x
  simp only [orthonormalPolynomial, eval_mul, eval_C, particleWeight_eq_one_sub,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, ← hs]
  field_simp

private theorem integrable_weighted_orthonormalProduct {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine) (hw : SpectralMeasureSpec R w)
    (α : ℝ) (l : Level) (i j : ℕ) :
    Integrable (fun x => (orthonormalPolynomial R l i).eval x *
      (orthonormalPolynomial R l j).eval x * saddleWeight α x) (rowMeasure R w l) := by
  have hm : Measurable (saddleWeight α) := by
    exact measurable_const.ite measurableSet_Ioi
      (measurable_const.ite (measurableSet_singleton α) measurable_const)
  apply (orthonormalPolynomial_integrable hR hL hw l i j).mono
  · exact ((by fun_prop : Measurable (fun x => (orthonormalPolynomial R l i).eval x *
        (orthonormalPolynomial R l j).eval x)).mul hm).aestronglyMeasurable
  filter_upwards with x
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rcases lt_trichotomy x α with h | rfl | h
  · simp [h]
  · norm_num
  · simp [saddleWeight_of_gt h]

/-- Orthogonality turns `I - K_particle` on one level into the upper-tail
spectral kernel, keeping the half weight on both sides at the threshold. -/
theorem singleLevelHoleKernel_eq_complement {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine) (hw : SpectralMeasureSpec R w)
    (α : ℝ) (l : Level) (i j : ℕ) :
    singleLevelHoleKernel R w α l i j =
      (if i = j then 1 else 0) - singleLevelParticleKernel R w α l i j := by
  unfold singleLevelParticleKernel singleLevelHoleKernel
  simp_rw [particleWeight_eq_one_sub, mul_sub, mul_one]
  rw [integral_sub (orthonormalPolynomial_integrable hR hL hw l i j)
    (integrable_weighted_orthonormalProduct hR hL hw α l i j),
    orthonormalPolynomial_orthogonality hR hL hw l i j]
  ring

/-- At an atom-free threshold the hole formula is exactly the cited
Borodin–Olshanski upper spectral integral. -/
theorem singleLevelHoleKernel_eq_upper_of_no_atom (R : Rates) (w : Measure ℝ)
    (α : ℝ) (l : Level) (i j : ℕ) (h : rowMeasure R w l {α} = 0) :
    singleLevelHoleKernel R w α l i j =
      ∫ x in Set.Ici α, (orthonormalPolynomial R l i).eval x *
        (orthonormalPolynomial R l j).eval x ∂rowMeasure R w l := by
  rw [singleLevelHoleKernel, ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  have hne : ∀ᵐ x ∂rowMeasure R w l, x ≠ α := ae_iff.mpr (by simpa using h)
  filter_upwards [hne] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · simp [Set.indicator, not_le_of_gt hlt, hlt]
  · simp [Set.indicator, hgt.le, saddleWeight_of_gt hgt]

end KM.ScalingLimit
