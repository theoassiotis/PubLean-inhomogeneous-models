module

public import KM.SpectralTails

/-! Resolvent coefficients for the spectral measures specified in §6 of
arXiv:1709.10444v2. Their difference obeys the homogeneous three-term
recurrence. Equation (9) forces its initial coefficient to vanish by
finite Bessel bounds, without assuming completeness of the orthogonal
polynomials or a bounded support. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Polynomial Filter
open scoped BigOperators ENNReal Topology
namespace KM.StieltjesResolventRecurrence

/-- Resolvent test function. The possible pole lies outside the measure's
live support because the resolvent parameter is positive. -/
def invShift (a x : ℝ) : ℝ := (a+x)⁻¹

def coeff (R : Rates) (μ : Measure ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  ∫ x, (Q R false n).eval x * invShift a x ∂μ

theorem ae_nonnegative {R : Rates} {μ : Measure ℝ} (hμ : SpectralMeasureSpec R μ) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff]
  have he : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by
    ext x
    exact not_le
  rw [he]
  exact hμ.2.1

theorem invShift_memLp {R : Rates} {μ : Measure ℝ} (hμ : SpectralMeasureSpec R μ)
    {a : ℝ} (ha : 0 < a) :
    MemLp (invShift a) 2 μ := by
  let : IsProbabilityMeasure μ := hμ.1
  have hm : Measurable (invShift a) := (measurable_const.add measurable_id).inv
  apply MemLp.of_bound hm.aestronglyMeasurable a⁻¹
  filter_upwards [ae_nonnegative hμ] with x hx
  have hp : 0 < a+x := lt_of_lt_of_le ha (le_add_of_nonneg_right hx)
  rw [invShift, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  exact (inv_le_inv₀ hp ha).2 (le_add_of_nonneg_right hx)

theorem coeff_integrable (R : Rates) (hR : PositiveRates R) {μ : Measure ℝ}
    (hμ : SpectralMeasureSpec R μ) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Integrable (fun x => (Q R false n).eval x * invShift a x) μ :=
  integrable_polynomial_mul_of_memLp_two hR hμ (invShift_memLp hμ ha) (Q R false n)

theorem integral_Q (R : Rates) {μ : Measure ℝ} (hμ : SpectralMeasureSpec R μ) (n : ℕ) :
    (∫ x, (Q R false n).eval x ∂μ) = if n=0 then 1 else 0 := by
  simpa only [Q_zero, eval_one, mul_one, Nat.cast_zero, weight_zero, inv_one] using
    (hμ.2.2 n 0).2

theorem coeff_zero (R : Rates) (μ : Measure ℝ) (a : ℝ) :
    coeff R μ a 0 = ∫ x, invShift a x ∂μ := by simp [coeff]

/-- Initial resolvent equation, with the reflecting endpoint's exact
constant term from the probability spectral measure. -/
theorem coeff_initial (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    {μ : Measure ℝ} (hμ : SpectralMeasureSpec R μ) {a : ℝ} (ha : 0 < a) :
    R.birth 0 * coeff R μ a 1 = (R.birth 0+a) * coeff R μ a 0 - 1 := by
  let : IsProbabilityMeasure μ := hμ.1
  have hfe : (fun x => R.birth 0 * ((Q R false 1).eval x * invShift a x))
      =ᵐ[μ] (fun x => (R.birth 0+a) * invShift a x - 1) := by
    filter_upwards [ae_nonnegative hμ] with x hx
    have hb := congrArg (fun p : Polynomial ℝ => p.eval x) (Q_false_initial hR hL)
    simp only [eval_mul, eval_C, eval_sub, eval_X] at hb
    have hx' : a+x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha (le_add_of_nonneg_right hx))
    simp only [invShift, ← mul_assoc, hb]
    field_simp
    ring
  have h := integral_congr_ae hfe
  rw [integral_const_mul,
    integral_sub ((show Integrable (invShift a) μ from
      by simpa only [Q_zero, eval_one, one_mul] using coeff_integrable R hR hμ ha 0).const_mul _)
      (integrable_const _),
    integral_const_mul, integral_const] at h
  simpa only [coeff, Q_zero, eval_one, one_mul, probReal_univ, smul_eq_mul] using h

theorem coeff_recurrence (R : Rates) (hR : PositiveRates R)
    {μ : Measure ℝ} (hμ : SpectralMeasureSpec R μ) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    R.birth ((n : ℤ)+1) * coeff R μ a (n+2) =
      (R.birth ((n : ℤ)+1) + R.death ((n : ℤ)+1) + a) * coeff R μ a (n+1) -
        R.death ((n : ℤ)+1) * coeff R μ a n := by
  let b := R.birth ((n : ℤ)+1)
  let d := R.death ((n : ℤ)+1)
  have hfe : (fun x => b * ((Q R false (n+2)).eval x * invShift a x)) =ᵐ[μ]
    (fun x => (b+d+a) * ((Q R false (n+1)).eval x * invShift a x) -
      d * ((Q R false n).eval x * invShift a x) - (Q R false (n+1)).eval x) := by
    filter_upwards [ae_nonnegative hμ] with x hx
    have hb := congrArg (fun p : Polynomial ℝ => p.eval x) (Q_false_recurrence hR n)
    simp only [eval_mul, eval_C, eval_sub, eval_X] at hb
    have he : b * (Q R false (n+2)).eval x =
        (b+d-x) * (Q R false (n+1)).eval x - d * (Q R false n).eval x := hb
    have hx' : a+x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha (le_add_of_nonneg_right hx))
    simp only [invShift, ← mul_assoc, he]
    field_simp
    ring
  have h := integral_congr_ae hfe
  have hq (j : ℕ) := coeff_integrable R hR hμ ha j
  let g₁ := fun x => (b+d+a) * ((Q R false (n+1)).eval x * invShift a x)
  let g₂ := fun x => d * ((Q R false n).eval x * invShift a x)
  let g₃ := fun x => (Q R false (n+1)).eval x
  change _ = integral μ ((g₁ - g₂) - g₃) at h
  have hg₁ : Integrable g₁ μ := (hq (n+1)).const_mul _
  have hg₂ : Integrable g₂ μ := (hq n).const_mul _
  have hg₃ : Integrable g₃ μ := integrable_Q_of_spectralMeasureSpec hμ _
  rw [integral_const_mul,
    integral_sub' (hg₁.sub hg₂) hg₃, integral_sub' hg₁ hg₂] at h
  rw [show g₁ = _ from rfl, show g₂ = _ from rfl, show g₃ = _ from rfl,
    integral_const_mul, integral_const_mul, integral_Q R hμ (n+1)] at h
  simpa [coeff, b, d] using h

/-- The difference of two actual coefficient sequences has the unique
homogeneous solution with its own initial value. -/
theorem coeff_sub_eq (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    {μ ν : Measure ℝ} (hμ : SpectralMeasureSpec R μ) (hν : SpectralMeasureSpec R ν)
    {a : ℝ} (ha : 0 < a) (n : ℕ) :
    coeff R μ a n - coeff R ν a n =
      (coeff R μ a 0 - coeff R ν a 0) * (Q R false n).eval (-a) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    apply mul_left_cancel₀ (show R.birth 0 ≠ 0 by simpa using (hR.birth_nat_pos 0).ne')
    have hm := coeff_initial R hR hL hμ ha
    have hn := coeff_initial R hR hL hν ha
    have hq := congrArg (fun p : Polynomial ℝ => p.eval (-a)) (Q_false_initial hR hL)
    simp only [eval_mul, eval_C, eval_sub, eval_X] at hq
    linear_combination hm - hn - (coeff R μ a 0 - coeff R ν a 0) * hq
  | more n h₀ h₁ =>
    apply mul_left_cancel₀ (show R.birth ((n : ℤ)+1) ≠ 0 by
      simpa only [Nat.cast_succ] using (hR.birth_nat_pos (n+1)).ne')
    have hm := coeff_recurrence R hR hμ ha n
    have hn := coeff_recurrence R hR hν ha n
    have hq := congrArg (fun p : Polynomial ℝ => p.eval (-a)) (Q_false_recurrence hR n)
    simp only [eval_mul, eval_C, eval_sub, eval_X] at hq
    linear_combination hm - hn - (coeff R μ a 0 - coeff R ν a 0) * hq +
      (R.birth ((n : ℤ)+1) + R.death ((n : ℤ)+1) + a) * h₁ -
      R.death ((n : ℤ)+1) * h₀

/-- The weighted increments are exact positive sums at negative spectral
parameter. This is §6 (65)–(66) evaluated at `-a`. -/
theorem eval_increment (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    (a : ℝ) (n : ℕ) :
    (Q R false (n+1)).eval (-a) - (Q R false n).eval (-a) =
      a * (R.birth n * weight R n)⁻¹ *
        ∑ j ∈ Finset.range (n+1), weight R j * (Q R false j).eval (-a) := by
  have hw := congrArg (fun p : Polynomial ℝ => p.eval (-a)) (Q_weighted_sum hR hL n)
  have hi := congrArg (fun p : Polynomial ℝ => p.eval (-a)) (Q_dual_increment hR hL n)
  simp only [eval_finsetSum, eval_mul, eval_C] at hw
  simp only [eval_mul, eval_C, eval_neg, eval_X, neg_neg, eval_sub] at hi
  rw [← hw] at hi
  have hp : 0 < R.birth n * weight R n := mul_pos (hR.birth_nat_pos n) (hR.weight_nat_pos n)
  calc
    _ = (a * ∑ j ∈ Finset.range (n+1), weight R j * (Q R false j).eval (-a)) /
        (R.birth n * weight R n) :=
      (eq_div_iff hp.ne').2 ((mul_comm _ _).trans hi.symm)
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem eval_ge_one (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    {a : ℝ} (ha : 0 < a) (n : ℕ) : 1 ≤ (Q R false n).eval (-a) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hsum : 0 ≤ ∑ j ∈ Finset.range (n+1), weight R j * (Q R false j).eval (-a) := by
        apply Finset.sum_nonneg
        intro j hj
        exact mul_nonneg (hR.weight_nat_pos j).le
          (zero_le_one.trans (ih j (Finset.mem_range.mp hj)))
      have hp : 0 ≤ a * (R.birth n * weight R n)⁻¹ := by
        apply mul_nonneg ha.le
        exact inv_nonneg.mpr (mul_pos (hR.birth_nat_pos n) (hR.weight_nat_pos n)).le
      have hi := eval_increment R hR hL a n
      linarith [mul_nonneg hp hsum, ih n (Nat.lt_succ_self n)]

theorem eval_ge_cumulative_inverse (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    {a : ℝ} (ha : 0 < a) (n : ℕ) :
    1 + a * (∑ j ∈ Finset.range n, (R.birth j * weight R j)⁻¹) ≤ (Q R false n).eval (-a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsum : 1 ≤ ∑ j ∈ Finset.range (n+1), weight R j * (Q R false j).eval (-a) := by
      convert Finset.single_le_sum
        (f := fun j : ℕ => weight R j * (Q R false j).eval (-a))
        (fun j _ => mul_nonneg (hR.weight_nat_pos j).le (zero_le_one.trans (eval_ge_one R hR hL ha j)))
        (show 0 ∈ Finset.range (n+1) from Finset.mem_range.mpr (Nat.zero_lt_succ n)) using 1
      simp
    have hp : 0 ≤ a * (R.birth n * weight R n)⁻¹ := by
      apply mul_nonneg ha.le
      exact inv_nonneg.mpr (mul_pos (hR.birth_nat_pos n) (hR.weight_nat_pos n)).le
    have hi := eval_increment R hR hL a n
    have hb := mul_le_mul_of_nonneg_left hsum hp
    rw [Finset.sum_range_succ, mul_add]
    linarith

private theorem integral_poly_sum_mul (R : Rates) {μ : Measure ℝ} (s : Finset ℕ)
    (c : ℕ → ℝ) (g : ℝ → ℝ)
    (hg : ∀ j, Integrable (fun x => (Q R false j).eval x * g x) μ) :
    (∫ x, (∑ j ∈ s, C (c j) * Q R false j).eval x * g x ∂μ) =
      ∑ j ∈ s, c j * (∫ x, (Q R false j).eval x * g x ∂μ) := by
  simp only [eval_finsetSum, eval_mul, eval_C, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum s (fun j _ => (hg j).const_mul (c j))]
  simp_rw [integral_const_mul]

/-- The finite orthogonal projection bound for actual resolvent coefficients. -/
theorem finite_bessel (R : Rates) (hR : PositiveRates R) {μ : Measure ℝ}
    (hμ : SpectralMeasureSpec R μ) {a : ℝ} (ha : 0 < a) (s : Finset ℕ) :
    (∑ n ∈ s, weight R n * coeff R μ a n ^ 2) ≤ (a⁻¹) ^ 2 := by
  let : IsProbabilityMeasure μ := hμ.1
  let f := invShift a
  let c (j : ℕ) := weight R j * coeff R μ a j
  let P := ∑ j ∈ s, C (c j) * Q R false j
  let S := ∑ j ∈ s, weight R j * coeff R μ a j ^ 2
  have hf : MemLp f 2 μ := invShift_memLp hμ ha
  have hP : MemLp (fun x => P.eval x) 2 μ := memLp_two_polynomial_of_spectralMeasureSpec hR hμ P
  have hQ (j : ℕ) (hj : j ∈ s) :
      (∫ x, (Q R false j).eval x * P.eval x ∂μ) = coeff R μ a j := by
    simp only [mul_comm (eval _ (Q R false j)), P]
    rw [integral_poly_sum_mul R s c _ (fun i => (hμ.2.2 i j).1)]
    simp_rw [(hμ.2.2 _ _).2]
    rw [Finset.sum_eq_single j]
    · simp only [c, eq_self, ite_true]
      field_simp [(hR.weight_nat_pos j).ne']
    · intro i _ hij
      rw [ite_eq_right hij, mul_zero]
    · exact fun hj' => (hj' hj).elim
  have hcross : (∫ x, P.eval x * f x ∂μ) = S := by
    rw [show P = ∑ j ∈ s, C (c j) * Q R false j from rfl,
      integral_poly_sum_mul R s c f (coeff_integrable R hR hμ ha)]
    apply Finset.sum_congr rfl
    intro j _
    change c j * coeff R μ a j = _
    ring
  have hnorm : (∫ x, P.eval x * P.eval x ∂μ) = S := by
    conv_lhs => enter [2, x, 1]; unfold P
    rw [integral_poly_sum_mul R s c _ (fun j =>
      integrable_polynomial_mul_of_memLp_two hR hμ hP (Q R false j))]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hQ j hj]
    ring
  have hff : Integrable (fun x => f x * f x) μ := hf.integrable_mul hf
  have hPf : Integrable (fun x => P.eval x * f x) μ := hP.integrable_mul hf
  have hPP : Integrable (fun x => P.eval x * P.eval x) μ := hP.integrable_mul hP
  have hresidue : 0 ≤ ∫ x, (f x - P.eval x)^2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg (f x - P.eval x))
  have hpoint :
      (fun x => (f x - P.eval x)^2) =
        (fun x => f x * f x) - (fun x => 2 * (P.eval x * f x)) +
        (fun x => P.eval x * P.eval x) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hPf' : Integrable (fun x => 2 * (P.eval x * f x)) μ := hPf.const_mul _
  rw [hpoint, integral_add' (hff.sub hPf') hPP,
    integral_sub' hff hPf', integral_const_mul, hcross, hnorm] at hresidue
  have hnorm_bound : (∫ x, f x * f x ∂μ) ≤ (a⁻¹)^2 := by
    calc
      _ ≤ ∫ _ : ℝ, (a⁻¹)^2 ∂μ := by
        apply integral_mono_ae hff (integrable_const _)
        filter_upwards [ae_nonnegative hμ] with x hx
        have hp : 0 < a+x := lt_of_lt_of_le ha (le_add_of_nonneg_right hx)
        have hle : f x ≤ a⁻¹ := (inv_le_inv₀ hp ha).2 (le_add_of_nonneg_right hx)
        simpa only [pow_two] using
          mul_le_mul hle hle (inv_nonneg.mpr hp.le) (inv_nonneg.mpr ha.le)
      _ = _ := by simp
  change S ≤ _
  linarith

private theorem cumulative_inverse_tsum (R : Rates) (hN : NaturalHalfLine R) :
    (∑' n : ℕ, ENNReal.ofReal (weight R n) *
      ∑ j ∈ Finset.range n, ENNReal.ofReal ((R.birth j * weight R j)⁻¹)) = ∞ := by
  let F : ℕ → ℕ → ℝ≥0∞ := fun n j => if j < n then
    ENNReal.ofReal (weight R n) * ENNReal.ofReal ((R.birth j * weight R j)⁻¹) else 0
  calc
    _ = ∑' n : ℕ, ∑' j : ℕ, F n j := by
      apply tsum_congr
      intro n
      rw [tsum_eq_sum (s := Finset.range n) (fun j hj => by
        exact ite_eq_right (by simpa only [Finset.mem_range] using hj)),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact (ite_eq_left (Finset.mem_range.mp hj)).symm
    _ = ∑' j : ℕ, ∑' n : ℕ, F n j := ENNReal.tsum_comm
    _ = ∑' j : ℕ, ENNReal.ofReal ((R.birth j * weight R j)⁻¹) *
        ∑' n : ℕ, if j < n then ENNReal.ofReal (weight R n) else 0 := by
      apply tsum_congr
      intro j
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      by_cases hj : j < n <;> simp [F, hj, mul_comm]
    _ = ∞ := hN.2

/-- At a negative spectral parameter the recurrence solution fails the
weighted square-summability forced on resolvent coefficients. -/
theorem eval_weighted_sq_tsum_eq_top (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R) {a : ℝ} (ha : 0 < a) :
    (∑' n : ℕ, ENNReal.ofReal (weight R n * ((Q R false n).eval (-a))^2)) = ∞ := by
  apply top_unique
  calc
    ∞ = ENNReal.ofReal a *
        ∑' n : ℕ, ENNReal.ofReal (weight R n) *
          ∑ j ∈ Finset.range n, ENNReal.ofReal ((R.birth j * weight R j)⁻¹) := by
      rw [cumulative_inverse_tsum R hN,
        ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr ha))]
    _ ≤ _ := by
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro n
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
        (inv_pos.mpr (mul_pos (hR.birth_nat_pos j) (hR.weight_nat_pos j))).le)]
      rw [mul_left_comm, ← ENNReal.ofReal_mul ha.le,
        ← ENNReal.ofReal_mul (hR.weight_nat_pos n).le]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (hR.weight_nat_pos n).le
      have hQ := eval_ge_one R hR hL ha n
      calc
        _ ≤ (Q R false n).eval (-a) := by
          linarith [eval_ge_cumulative_inverse R hR hL ha n]
        _ ≤ _ := by
          rw [pow_two]
          conv_lhs => rw [← one_mul (eval (-a) (Q R false n))]
          exact mul_le_mul_of_nonneg_right hQ (zero_le_one.trans hQ)

theorem coeff_diff_sq_tsum_le (R : Rates) (hR : PositiveRates R)
    {μ ν : Measure ℝ} (hμ : SpectralMeasureSpec R μ) (hν : SpectralMeasureSpec R ν)
    {a : ℝ} (ha : 0 < a) :
    (∑' n : ℕ, ENNReal.ofReal (weight R n * (coeff R μ a n - coeff R ν a n)^2))
      ≤ ENNReal.ofReal (4 * (a⁻¹)^2) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro N
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ =>
    mul_nonneg (hR.weight_nat_pos n).le (sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        (2 * (weight R n * coeff R μ a n ^ 2) + 2 * (weight R n * coeff R ν a n ^ 2)) := by
      apply Finset.sum_le_sum
      intro n _
      have hsq : (coeff R μ a n - coeff R ν a n)^2 ≤
          2 * coeff R μ a n ^ 2 + 2 * coeff R ν a n ^ 2 := by
        nlinarith [sq_nonneg (coeff R μ a n + coeff R ν a n)]
      have hw := mul_le_mul_of_nonneg_left hsq (hR.weight_nat_pos n).le
      linarith only [hw]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith only [finite_bessel R hR hμ ha (Finset.range N),
        finite_bessel R hR hν ha (Finset.range N)]

/-- Natural-boundary orthogonality determines all positive resolvent tests
of the reflecting spectral measure. -/
theorem resolvent_eq (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    (hN : NaturalHalfLine R) {μ ν : Measure ℝ}
    (hμ : SpectralMeasureSpec R μ) (hν : SpectralMeasureSpec R ν)
    (a : ℝ) (ha : 0 < a) :
    (∫ x, 1 / (a + x) ∂μ) = ∫ x, 1 / (a + x) ∂ν := by
  have hz : coeff R μ a 0 - coeff R ν a 0 = 0 := by
    by_contra hc
    have hpositive : 0 < (coeff R μ a 0 - coeff R ν a 0)^2 := sq_pos_of_ne_zero hc
    have he (n : ℕ) :
        ENNReal.ofReal (weight R n * (coeff R μ a n - coeff R ν a n)^2) =
          ENNReal.ofReal ((coeff R μ a 0 - coeff R ν a 0)^2) *
            ENNReal.ofReal (weight R n * ((Q R false n).eval (-a))^2) := by
      rw [coeff_sub_eq R hR hL hμ hν ha, ← ENNReal.ofReal_mul hpositive.le]
      congr 1
      ring
    have hfinite := coeff_diff_sq_tsum_le R hR hμ hν ha
    simp_rw [he] at hfinite
    rw [ENNReal.tsum_mul_left, eval_weighted_sq_tsum_eq_top R hR hL hN ha,
      ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hpositive))] at hfinite
    exact ENNReal.ofReal_ne_top (top_unique hfinite)
  have h := sub_eq_zero.mp hz
  simpa only [coeff_zero, invShift, one_div] using h

end KM.StieltjesResolventRecurrence
