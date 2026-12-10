module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.Polynomial

                                                                                  

                                                                               
                                                                           
                                                                      
                                                              
  

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace KM.WeakPolynomialMoments

/-- A uniformly bounded continuous nonnegative moment remains finite at a weak limit.
The test function itself need not be bounded. -/
theorem integrable_nonneg_of_weak_limit
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hweak : Tendsto μs atTop (𝓝 μ)) {f : ℝ → ℝ} (hf : Continuous f)
    (hnonneg : ∀ x, 0 ≤ f x) {C : ℝ}
    (hi : ∀ n, Integrable f (μs n : Measure ℝ))
    (hb : ∀ n, ∫ x, f x ∂(μs n : Measure ℝ) ≤ C) :
    Integrable f (μ : Measure ℝ) ∧ ∫ x, f x ∂(μ : Measure ℝ) ≤ C := by
  have hC : 0 ≤ C := (integral_nonneg (hnonneg)).trans (hb 0)
  have hlin : ∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure ℝ) ≤ ENNReal.ofReal C := by
    apply (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      hf hnonneg (fun G hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto
        hweak hG)).trans
    apply liminf_le_of_frequently_le'
    exact .of_forall fun n ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall hnonneg)]
      exact ENNReal.ofReal_le_ofReal (hb n)
  have hint : Integrable f (μ : Measure ℝ) :=
    ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hnonneg)).2
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnonneg)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff hC).1 hlin

/-- Clipping a continuous real function to `[-M,M]`. -/
def clip (f : ℝ → ℝ) (hf : Continuous f) (M : ℝ) (hM : 0 ≤ M) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max (-M) (min M (f x)), continuous_const.max (continuous_const.min hf)⟩
    (2 * M) (by
      intro x y
      change dist (max (-M) (min M (f x))) (max (-M) (min M (f y))) ≤ 2 * M
      rw [Real.dist_eq, abs_le]
      have hxlo := le_max_left (-M) (min M (f x))
      have hylo := le_max_left (-M) (min M (f y))
      have hxhi : max (-M) (min M (f x)) ≤ M := max_le (by linarith) (min_le_left _ _)
      have hyhi : max (-M) (min M (f y)) ≤ M := max_le (by linarith) (min_le_left _ _)
      constructor <;> linarith)

/-- The square gives an explicit clipping error; no uniform-integrability premise is used. -/
theorem abs_sub_clip_le_sq_div (f : ℝ → ℝ) (hf : Continuous f)
    {M : ℝ} (hM : 0 < M) (x : ℝ) :
    |f x - clip f hf M hM.le x| ≤ f x ^ 2 / M := by
  change |f x - max (-M) (min M (f x))| ≤ f x ^ 2 / M
  rcases le_total (f x) (-M) with hx | hx
  · rw [min_eq_right (by linarith : f x ≤ M), max_eq_left hx,
      abs_of_nonpos (by linarith : f x - -M ≤ 0)]
    apply (le_div_iff₀ hM).2
    nlinarith [sq_nonneg (f x + M)]
  · rcases le_total (f x) M with hx' | hx'
    · rw [min_eq_right hx', max_eq_right hx, sub_self, abs_zero]
      exact div_nonneg (sq_nonneg _) hM.le
    · rw [min_eq_left hx', max_eq_right (by linarith : -M ≤ M),
        abs_of_nonneg (by linarith : 0 ≤ f x - M)]
      apply (le_div_iff₀ hM).2
      nlinarith [sq_nonneg (f x - M)]

theorem integrable_of_integrable_sq {ν : Measure ℝ} [IsFiniteMeasure ν]
    {f : ℝ → ℝ} (hf : Continuous f) (hsq : Integrable (fun x ↦ f x ^ 2) ν) :
    Integrable f ν :=
  ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hsq).integrable (by norm_num)

/-- The difference of the actual integrals has the same explicit clipping bound. -/
theorem abs_integral_sub_clip_le {ν : Measure ℝ} [IsFiniteMeasure ν]
    {f : ℝ → ℝ} (hf : Continuous f) (hsq : Integrable (fun x ↦ f x ^ 2) ν)
    {M : ℝ} (hM : 0 < M) :
    |(∫ x, f x ∂ν) - ∫ x, clip f hf M hM.le x ∂ν| ≤
      (∫ x, f x ^ 2 ∂ν) / M := by
  rw [← integral_sub (integrable_of_integrable_sq hf hsq)
    ((clip f hf M hM.le).integrable ν)]
  calc
    |∫ x, f x - clip f hf M hM.le x ∂ν| ≤
        ∫ x, |f x - clip f hf M hM.le x| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ x, f x ^ 2 / M ∂ν := integral_mono
      ((integrable_of_integrable_sq hf hsq).sub ((clip f hf M hM.le).integrable ν)).abs
      (hsq.div_const M) (abs_sub_clip_le_sq_div f hf hM)
    _ = (∫ x, f x ^ 2 ∂ν) / M := by simp only [div_eq_mul_inv, integral_mul_const]

/-- Uniformly bounded square moments pass to the weak limit and force convergence
of first moments of a continuous function. -/
theorem continuous_moment_of_weak_limit
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hweak : Tendsto μs atTop (𝓝 μ)) {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hi : ∀ n, Integrable (fun x ↦ f x ^ 2) (μs n : Measure ℝ))
    (hb : ∀ n, ∫ x, f x ^ 2 ∂(μs n : Measure ℝ) ≤ C) :
    Integrable (fun x ↦ f x ^ 2) (μ : Measure ℝ) ∧
    (∫ x, f x ^ 2 ∂(μ : Measure ℝ) ≤ C) ∧
    Integrable f (μ : Measure ℝ) ∧
    Tendsto (fun n ↦ ∫ x, f x ∂(μs n : Measure ℝ)) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure ℝ))) := by
  obtain ⟨hsq, hbound⟩ := integrable_nonneg_of_weak_limit hweak (hf.pow 2)
    (fun x ↦ sq_nonneg (f x)) hi hb
  refine ⟨hsq, hbound, integrable_of_integrable_sq hf hsq, ?_⟩
  have hC : 0 ≤ C := (integral_nonneg (fun x ↦ sq_nonneg (f x))).trans (hb 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := 3 * (C + 1) / ε
  have hM : 0 < M := by dsimp [M]; positivity
  have hsmall : C / M < ε / 3 := by
    apply (div_lt_iff₀ hM).2
    have heq : ε / 3 * M = C + 1 := by dsimp [M]; field_simp
    linarith
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak
    (clip f hf M hM.le)
  filter_upwards [(Metric.tendsto_nhds.mp ht) (ε / 3) (by positivity)] with n hn
  simp only [Real.dist_eq] at hn ⊢
  have hnerr : |(∫ x, f x ∂(μs n : Measure ℝ)) -
      ∫ x, clip f hf M hM.le x ∂(μs n : Measure ℝ)| < ε / 3 :=
    ((abs_integral_sub_clip_le hf (hi n) hM).trans (div_le_div_of_nonneg_right
      (hb n) hM.le)).trans_lt hsmall
  have hμerr : |(∫ x, clip f hf M hM.le x ∂(μ : Measure ℝ)) -
      ∫ x, f x ∂(μ : Measure ℝ)| < ε / 3 := by
    rw [abs_sub_comm]
    exact ((abs_integral_sub_clip_le hf hsq hM).trans
      (div_le_div_of_nonneg_right hbound hM.le)).trans_lt hsmall
  calc
    |(∫ x, f x ∂(μs n : Measure ℝ)) - ∫ x, f x ∂(μ : Measure ℝ)| ≤
        |(∫ x, f x ∂(μs n : Measure ℝ)) -
          ∫ x, clip f hf M hM.le x ∂(μs n : Measure ℝ)| +
        |(∫ x, clip f hf M hM.le x ∂(μs n : Measure ℝ)) -
          ∫ x, f x ∂(μ : Measure ℝ)| := abs_sub_le _ _ _
    _ ≤ |(∫ x, f x ∂(μs n : Measure ℝ)) -
          ∫ x, clip f hf M hM.le x ∂(μs n : Measure ℝ)| +
        (|(∫ x, clip f hf M hM.le x ∂(μs n : Measure ℝ)) -
          ∫ x, clip f hf M hM.le x ∂(μ : Measure ℝ)| +
        |(∫ x, clip f hf M hM.le x ∂(μ : Measure ℝ)) -
          ∫ x, f x ∂(μ : Measure ℝ)|) := add_le_add (le_refl _) (abs_sub_le _ _ _)
    _ < ε := by linarith

/-- Polynomial specialization, retaining the actual limit square-moment bound. -/
theorem polynomial_moment_of_weak_limit
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hweak : Tendsto μs atTop (𝓝 μ)) (p : Polynomial ℝ)
    {C : ℝ} (hi : ∀ n, Integrable (fun x ↦ p.eval x ^ 2) (μs n : Measure ℝ))
    (hb : ∀ n, ∫ x, p.eval x ^ 2 ∂(μs n : Measure ℝ) ≤ C) :
    Integrable (fun x ↦ p.eval x ^ 2) (μ : Measure ℝ) ∧
    (∫ x, p.eval x ^ 2 ∂(μ : Measure ℝ) ≤ C) ∧
    Integrable (fun x ↦ p.eval x) (μ : Measure ℝ) ∧
    Tendsto (fun n ↦ ∫ x, p.eval x ∂(μs n : Measure ℝ)) atTop
      (𝓝 (∫ x, p.eval x ∂(μ : Measure ℝ))) :=
  continuous_moment_of_weak_limit hweak p.continuous hi hb

/-- A finite initial segment does not matter: square integrability and its bound
need hold only eventually. -/
theorem polynomial_moment_of_weak_limit_eventually
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hweak : Tendsto μs atTop (𝓝 μ)) (p : Polynomial ℝ) {C : ℝ}
    (hsq : ∀ᶠ n in atTop, Integrable (fun x ↦ p.eval x ^ 2) (μs n : Measure ℝ) ∧
      ∫ x, p.eval x ^ 2 ∂(μs n : Measure ℝ) ≤ C) :
    Integrable (fun x ↦ p.eval x ^ 2) (μ : Measure ℝ) ∧
    (∫ x, p.eval x ^ 2 ∂(μ : Measure ℝ) ≤ C) ∧
    Integrable (fun x ↦ p.eval x) (μ : Measure ℝ) ∧
    Tendsto (fun n ↦ ∫ x, p.eval x ∂(μs n : Measure ℝ)) atTop
      (𝓝 (∫ x, p.eval x ∂(μ : Measure ℝ))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsq
  have h := polynomial_moment_of_weak_limit
    (hweak.comp (tendsto_add_atTop_nat N)) p
    (fun n ↦ (hN (n + N) (Nat.le_add_left N n)).1)
    (fun n ↦ (hN (n + N) (Nat.le_add_left N n)).2)
  exact ⟨h.1, h.2.1, h.2.2.1, (tendsto_add_atTop_iff_nat N).1 h.2.2.2⟩

/-- Eventually exact finite polynomial moments identify the moment of the weak
limit, provided the actual finite square moments are eventually bounded. -/
theorem polynomial_integral_eq_of_eventually_eq
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hweak : Tendsto μs atTop (𝓝 μ)) (p : Polynomial ℝ) {C a : ℝ}
    (hsq : ∀ᶠ n in atTop, Integrable (fun x ↦ p.eval x ^ 2) (μs n : Measure ℝ) ∧
      ∫ x, p.eval x ^ 2 ∂(μs n : Measure ℝ) ≤ C)
    (heq : ∀ᶠ n in atTop, ∫ x, p.eval x ∂(μs n : Measure ℝ) = a) :
    Integrable (fun x ↦ p.eval x) (μ : Measure ℝ) ∧
      ∫ x, p.eval x ∂(μ : Measure ℝ) = a := by
  have h := polynomial_moment_of_weak_limit_eventually hweak p hsq
  have heq' : (fun n ↦ ∫ x, p.eval x ∂(μs n : Measure ℝ)) =ᶠ[atTop]
      (fun _ ↦ a) := heq
  exact ⟨h.2.2.1, tendsto_nhds_unique h.2.2.2 (tendsto_const_nhds.congr' heq'.symm)⟩

end KM.WeakPolynomialMoments
