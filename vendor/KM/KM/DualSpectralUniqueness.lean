module

public import KM.StieltjesResolventRecurrence
public import KM.StieltjesMeasureUniqueness
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! Uniqueness of the killed Siegmund dual's spectral measure in §6 of
arXiv:1709.10444v2 under the literal condition (64). L² orthogonality
forces square-summable resolvent coefficients, while (64) excludes any
nonzero homogeneous solution. The positive killing rate at zero remains
in the dual resolvent equation. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial Filter
open scoped BigOperators ENNReal
namespace KM.DualSpectralUniqueness

open StieltjesResolventRecurrence (invShift invShift_memLp)

def coeff (R : Rates) (μ : Measure ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  ∫ x, (Q R true n).eval x * invShift a x ∂μ

private theorem Q_memLp {R : Rates} {μ : Measure ℝ}
    (hμ : SpectralMeasureSpec (dualRates R) μ) (n : ℕ) :
    MemLp (fun x => (Q R true n).eval x) 2 μ := by
  apply (memLp_two_iff_integrable_sq (Q R true n).continuous.aestronglyMeasurable).2
  rw [show Q R true n = Q (dualRates R) false n from rfl]
  simpa only [pow_two] using (hμ.2.2 n n).1

private theorem inner_toLp {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx, Real.inner_apply, mul_comm]

/-- Normalizing the actual orthogonal polynomials permits the direct use of
Mathlib's Bessel summability in the dual measure's L² space. -/
theorem coeff_sq_summable {R : Rates} (hR : PositiveRates R) {μ : Measure ℝ}
    (hμ : SpectralMeasureSpec (dualRates R) μ) {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => dualWeight R n * (coeff R μ a n)^2) := by
  let q (n : ℕ) (x : ℝ) := Real.sqrt (dualWeight R n) * (Q R true n).eval x
  have hq (n : ℕ) : MemLp (q n) 2 μ := (Q_memLp hμ n).const_mul _
  let v (n : ℕ) := (hq n).toLp (q n)
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    unfold v
    rw [inner_toLp]
    have hmul :
        (fun x => q i x * q j x) =
          fun x => (Real.sqrt (dualWeight R i) * Real.sqrt (dualWeight R j)) *
            ((Q R true i).eval x * (Q R true j).eval x) := by
      funext x
      unfold q
      ring
    rw [hmul, integral_const_mul]
    have hij :
        (∫ x, (Q R true i).eval x * (Q R true j).eval x ∂μ) =
          if i = j then (dualWeight R j)⁻¹ else 0 := (hμ.2.2 i j).2
    rw [hij]
    split_ifs with h
    · subst j
      rw [← pow_two, Real.sq_sqrt (hR.dualWeight_nat_pos i).le,
        mul_inv_cancel₀ (hR.dualWeight_nat_pos i).ne']
    · rw [mul_zero]
  let f := (invShift_memLp hμ ha).toLp (invShift a)
  have hinner (n : ℕ) :
      inner ℝ (v n) f = Real.sqrt (dualWeight R n) * coeff R μ a n := by
    unfold v f
    rw [inner_toLp]
    simp only [q, mul_assoc, integral_const_mul, coeff]
  convert horth.inner_products_summable f using 1
  funext n
  rw [hinner, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hR.dualWeight_nat_pos n).le]

private theorem integral_recurrence {R : Rates} {μ : Measure ℝ}
    (hμ : SpectralMeasureSpec (dualRates R) μ)
    {a : ℝ} (ha : 0 < a) {birth death : ℝ} {p q r : Polynomial ℝ}
    (hq : MemLp q.eval 2 μ) (hr : MemLp r.eval 2 μ)
    (he : ∀ x : ℝ, birth * p.eval x = (birth+death-x) * q.eval x - death * r.eval x) :
    birth * (∫ x, p.eval x * invShift a x ∂μ) =
      (birth+death+a) * (∫ x, q.eval x * invShift a x ∂μ) -
        death * (∫ x, r.eval x * invShift a x ∂μ) - ∫ x, q.eval x ∂μ := by
  let : IsProbabilityMeasure μ := hμ.1
  let g₁ := fun x => (birth+death+a) * (q.eval x * invShift a x)
  let g₂ := fun x => death * (r.eval x * invShift a x)
  have hfe : (fun x => birth * (p.eval x * invShift a x)) =ᵐ[μ] (g₁ - g₂) - q.eval := by
    filter_upwards [hμ.ae_nonneg] with x hx
    have hx' : a+x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha (le_add_of_nonneg_right hx))
    simp only [Pi.sub_apply, g₁, g₂, invShift, ← mul_assoc, he]
    field_simp
    ring
  have hf := invShift_memLp hμ ha
  have hg₁ : Integrable g₁ μ := (hq.integrable_mul hf).const_mul _
  have hg₂ : Integrable g₂ μ := (hr.integrable_mul hf).const_mul _
  have hgq : Integrable q.eval μ := hq.integrable (by norm_num)
  have h := integral_congr_ae hfe
  rw [integral_const_mul, integral_sub' (hg₁.sub hg₂) hgq, integral_sub' hg₁ hg₂] at h
  simpa only [g₁, g₂, integral_const_mul] using h

/-- The correct wall term is the original birth rate at zero. -/
theorem coeff_initial {R : Rates} (hR : PositiveRates R)
    {μ : Measure ℝ} (hμ : SpectralMeasureSpec (dualRates R) μ) {a : ℝ} (ha : 0 < a) :
    R.death 1 * coeff R μ a 1 = (R.death 1 + R.birth 0 + a) * coeff R μ a 0 - 1 := by
  let : IsProbabilityMeasure μ := hμ.1
  have hev (x : ℝ) :
      R.death 1 * (Q R true 1).eval x =
        (R.death 1 + R.birth 0 - x) * (Q R true 0).eval x - R.birth 0 * (0 : ℝ[X]).eval x := by
    simpa using congrArg (fun p : Polynomial ℝ => p.eval x) (Q_true_initial hR)
  have hzero : MemLp (0 : ℝ[X]).eval 2 μ := by simp
  have h := integral_recurrence hμ ha (Q_memLp hμ 0) hzero hev
  simpa only [coeff, Q_zero, eval_zero, zero_mul, integral_zero, mul_zero,
    sub_zero, eval_one, integral_const, probReal_univ, smul_eq_mul, one_mul] using h

theorem coeff_recurrence {R : Rates} (hR : PositiveRates R)
    {μ : Measure ℝ} (hμ : SpectralMeasureSpec (dualRates R) μ)
    {a : ℝ} (ha : 0 < a) (n : ℕ) :
    R.death ((n : ℤ)+2) * coeff R μ a (n+2) =
      (R.death ((n : ℤ)+2) + R.birth ((n : ℤ)+1) + a) * coeff R μ a (n+1) -
        R.birth ((n : ℤ)+1) * coeff R μ a n := by
  have hev (x : ℝ) :
      R.death ((n : ℤ)+2) * (Q R true (n+2)).eval x =
        (R.death ((n : ℤ)+2) + R.birth ((n : ℤ)+1) - x) * (Q R true (n+1)).eval x -
          R.birth ((n : ℤ)+1) * (Q R true n).eval x := by
    simpa only [eval_mul, eval_C, eval_sub, eval_X] using
      congrArg (fun p : Polynomial ℝ => p.eval x) (Q_true_recurrence hR n)
  have h := integral_recurrence hμ ha (Q_memLp hμ (n+1)) (Q_memLp hμ n) hev
  have hzero : (∫ x, (Q R true (n+1)).eval x ∂μ) = 0 := by
    change (∫ x, (Q (dualRates R) false (n+1)).eval x ∂μ) = 0
    simpa using StieltjesResolventRecurrence.integral_Q (dualRates R) hμ (n+1)
  simpa only [coeff, hzero, sub_zero] using h

theorem coeff_sub_eq {R : Rates} (hR : PositiveRates R)
    {μ ν : Measure ℝ} (hμ : SpectralMeasureSpec (dualRates R) μ)
    (hν : SpectralMeasureSpec (dualRates R) ν) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    coeff R μ a n - coeff R ν a n =
      (coeff R μ a 0 - coeff R ν a 0) * (Q R true n).eval (-a) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    apply mul_left_cancel₀ (show R.death 1 ≠ 0 by simpa using (hR.death_nat_succ_pos 0).ne')
    have hm := coeff_initial hR hμ ha
    have hn := coeff_initial hR hν ha
    have hq := congrArg (fun p : Polynomial ℝ => p.eval (-a)) (Q_true_initial hR)
    simp only [eval_mul, eval_C, eval_sub, eval_X] at hq
    linear_combination hm - hn - (coeff R μ a 0 - coeff R ν a 0) * hq
  | more n h₀ h₁ =>
    apply mul_left_cancel₀ (show R.death ((n : ℤ)+2) ≠ 0 by
      simpa only [Nat.cast_succ, add_assoc, one_add_one_eq_two] using
        (hR.death_nat_succ_pos (n+1)).ne')
    have hm := coeff_recurrence hR hμ ha n
    have hn := coeff_recurrence hR hν ha n
    have hq := congrArg (fun p : Polynomial ℝ => p.eval (-a)) (Q_true_recurrence hR n)
    simp only [eval_mul, eval_C, eval_sub, eval_X] at hq
    linear_combination hm - hn - (coeff R μ a 0 - coeff R ν a 0) * hq +
      (R.death ((n : ℤ)+2) + R.birth ((n : ℤ)+1) + a) * h₁ -
      R.birth ((n : ℤ)+1) * h₀

/-- By (65), the literal dual condition (64) is a pointwise lower bound
for the square of the homogeneous recurrence solution. -/
theorem eval_weighted_sq_tsum_eq_top {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hD : DualDeterminate R) {a : ℝ} (ha : 0 < a) :
    (∑' n : ℕ, ENNReal.ofReal (dualWeight R n * ((Q R true n).eval (-a))^2)) = ∞ := by
  apply top_unique
  rw [← hD]
  apply ENNReal.tsum_le_tsum
  intro n
  let s := Finset.range (n+1)
  have hw : ∀ j : ℕ, 0 ≤ weight R j := fun j => (hR.weight_nat_pos j).le
  have hsum : 0 ≤ ∑ j ∈ s, weight R j := Finset.sum_nonneg fun j _ => hw j
  have hQ : (∑ j ∈ s, weight R j) ≤ (Q R true n).eval (-a) := by
    rw [Q_true_eval_weighted_sum hR hL]
    apply Finset.sum_le_sum
    intro j _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (StieltjesResolventRecurrence.eval_ge_one R hR hL ha j) (hw j)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw j), ← ENNReal.ofReal_pow hsum,
    ← ENNReal.ofReal_mul (hR.dualWeight_nat_pos n).le]
  exact ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hsum hQ 2) (hR.dualWeight_nat_pos n).le

private theorem coeff_sub_sq_summable {R : Rates} (hR : PositiveRates R)
    {μ ν : Measure ℝ} (hμ : SpectralMeasureSpec (dualRates R) μ)
    (hν : SpectralMeasureSpec (dualRates R) ν) {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => dualWeight R n * (coeff R μ a n - coeff R ν a n)^2) := by
  have hm := (coeff_sq_summable hR hμ ha).mul_left 2
  have hn := (coeff_sq_summable hR hν ha).mul_left 2
  apply Summable.of_nonneg_of_le (fun n =>
    mul_nonneg (hR.dualWeight_nat_pos n).le (sq_nonneg _)) _ (hm.add hn)
  intro n
  have h : (coeff R μ a n - coeff R ν a n)^2 ≤
      2 * coeff R μ a n ^ 2 + 2 * coeff R ν a n ^ 2 := by
    nlinarith [sq_nonneg (coeff R μ a n + coeff R ν a n)]
  simpa only [mul_add, ← mul_assoc, mul_comm (dualWeight R n) 2] using
    mul_le_mul_of_nonneg_left h (hR.dualWeight_nat_pos n).le

/-- All actually specified killed-dual spectral measures have equal
resolvent transforms. -/
theorem resolvent_eq {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hD : DualDeterminate R) {μ ν : Measure ℝ} (hμ : SpectralMeasureSpec (dualRates R) μ)
    (hν : SpectralMeasureSpec (dualRates R) ν) (a : ℝ) (ha : 0 < a) :
    (∫ x, 1/(a+x) ∂μ) = ∫ x, 1/(a+x) ∂ν := by
  have hz : coeff R μ a 0 - coeff R ν a 0 = 0 := by
    by_contra hc
    have hpositive : 0 < (coeff R μ a 0 - coeff R ν a 0)^2 := sq_pos_of_ne_zero hc
    have hfinite := ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (hR.dualWeight_nat_pos n).le (sq_nonneg _))
      (coeff_sub_sq_summable hR hμ hν ha)
    have he (n : ℕ) :
        ENNReal.ofReal (dualWeight R n * (coeff R μ a n - coeff R ν a n)^2) =
          ENNReal.ofReal ((coeff R μ a 0 - coeff R ν a 0)^2) *
            ENNReal.ofReal (dualWeight R n * ((Q R true n).eval (-a))^2) := by
      rw [coeff_sub_eq hR hμ hν ha, ← ENNReal.ofReal_mul hpositive.le]
      congr 1
      ring
    rw [show (∑' n : ℕ, ENNReal.ofReal
        (dualWeight R n * (coeff R μ a n - coeff R ν a n)^2)) =
          ENNReal.ofReal ((coeff R μ a 0 - coeff R ν a 0)^2) *
            ∑' n : ℕ, ENNReal.ofReal (dualWeight R n * ((Q R true n).eval (-a))^2) by
        simp_rw [he]
        exact ENNReal.tsum_mul_left,
      eval_weighted_sq_tsum_eq_top hR hL hD ha,
      ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hpositive))] at hfinite
    exact ENNReal.ofReal_ne_top hfinite
  simpa only [coeff, Q_zero, eval_one, one_mul, invShift, one_div] using sub_eq_zero.mp hz

theorem spectralMeasure_eq {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hD : DualDeterminate R) {μ ν : Measure ℝ} (hμ : SpectralMeasureSpec (dualRates R) μ)
    (hν : SpectralMeasureSpec (dualRates R) ν) : μ = ν := by
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure ν := hν.1
  exact StieltjesMeasureUniqueness.eq_of_resolvent_eq μ ν hμ.ae_nonneg hν.ae_nonneg
    (resolvent_eq hR hL hD hμ hν)

/-- An independently specified orthogonality measure for the killed dual
equals the source density transform of the reflecting measure. -/
theorem eq_dualSpectralMeasure {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hD : DualDeterminate R) {w μ : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (hμ : SpectralMeasureSpec (dualRates R) μ) : μ = dualSpectralMeasure R w :=
  spectralMeasure_eq hR hL hD hμ (spectralMeasureSpec_dualSpectralMeasure hR hL hw)

theorem existsUnique_spectralMeasure {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hD : DualDeterminate R) {w : Measure ℝ}
    (hw : SpectralMeasureSpec R w) : ∃! μ : Measure ℝ, SpectralMeasureSpec (dualRates R) μ :=
  ⟨dualSpectralMeasure R w, spectralMeasureSpec_dualSpectralMeasure hR hL hw,
    fun _ hμ => eq_dualSpectralMeasure hR hL hD hw hμ⟩

end KM.DualSpectralUniqueness
