module

public import KM.CompactSpectralUniqueness
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Separation of probability measures on the nonnegative real line by
their Stieltjes transforms. After x ↦ (1+x)⁻¹ the transforms recover every
moment on [0,1] using the resolvent difference identity. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Polynomial
open scoped BigOperators
namespace KM.StieltjesMeasureUniqueness

def compactify (x : ℝ) : ℝ := (1+x)⁻¹
def recover (u : ℝ) : ℝ := u⁻¹ - 1

theorem compactify_measurable : Measurable compactify := by
  unfold compactify
  fun_prop

theorem recover_measurable : Measurable recover := by
  unfold recover
  fun_prop

theorem recover_compactify (x : ℝ) : recover (compactify x) = x := by
  simp [recover, compactify]

theorem compactify_mem (x : ℝ) (hx : 0 ≤ x) : compactify x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨inv_nonneg.mpr (by positivity), ?_⟩
  exact inv_le_one_of_one_le₀ (by linarith)

theorem ae_compactify (μ : Measure ℝ) (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    ∀ᵐ u ∂μ.map compactify, u ∈ Icc (0 : ℝ) 1 := by
  exact (ae_map_iff compactify_measurable.aemeasurable
    (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1))).mpr (hμ.mono compactify_mem)

def moment (μ : Measure ℝ) (n : ℕ) : ℝ := ∫ u, u^n ∂μ

def resolventMonomial (n : ℕ) (a u : ℝ) : ℝ := u^n / (1+a*u)

def testedMoment (μ : Measure ℝ) (n : ℕ) (a : ℝ) : ℝ :=
  ∫ u, resolventMonomial n a u ∂μ

theorem pow_mem_unit (n : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    u^n ∈ Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg hu.1 _, pow_le_one₀ hu.1 hu.2⟩

theorem resolventMonomial_mem (n : ℕ) {a u : ℝ} (ha : 0 ≤ a) (hu : u ∈ Icc (0 : ℝ) 1) :
    resolventMonomial n a u ∈ Icc (0 : ℝ) 1 := by
  have hp := pow_mem_unit n hu
  have hd : 0 < 1 + a*u := by nlinarith [mul_nonneg ha hu.1]
  refine ⟨div_nonneg hp.1 hd.le, (div_le_one hd).mpr ?_⟩
  linarith [hp.2, mul_nonneg ha hu.1]

theorem resolventMonomial_measurable (n : ℕ) (a : ℝ) :
    Measurable (resolventMonomial n a) := by
  unfold resolventMonomial
  exact (show Measurable (fun u : ℝ => u^n) by fun_prop).div
    (show Measurable (fun u : ℝ => 1+a*u) by fun_prop)

theorem integrable_pow (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    Integrable (fun u : ℝ => u^n) μ := by
  apply (integrable_const (1 : ℝ)).mono (by fun_prop)
  filter_upwards [hμ] with u hu
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_mem_unit n hu).1,
    abs_one] using (pow_mem_unit n hu).2

theorem integrable_resolventMonomial (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) 1) (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    Integrable (resolventMonomial n a) μ := by
  apply (integrable_const (1 : ℝ)).mono (resolventMonomial_measurable n a).aestronglyMeasurable
  filter_upwards [hμ] with u hu
  simpa [Real.norm_eq_abs, abs_of_nonneg (resolventMonomial_mem n ha hu).1] using
    (resolventMonomial_mem n ha hu).2

theorem pow_sub_resolventMonomial (n : ℕ) {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    u^n - resolventMonomial n a u = a * resolventMonomial (n+1) a u := by
  have hD : 1 + a*u ≠ 0 := by nlinarith [mul_nonneg ha hu]
  simp only [resolventMonomial, pow_succ]
  field_simp
  try ring

theorem moment_sub_tested (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) 1) (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    moment μ n - testedMoment μ n a = a * testedMoment μ (n+1) a := by
  unfold moment testedMoment
  rw [← integral_sub (integrable_pow μ hμ n) (integrable_resolventMonomial μ hμ n a ha),
    ← integral_const_mul]
  exact integral_congr_ae (hμ.mono fun u hu => pow_sub_resolventMonomial n ha hu.1)

theorem moment_dist_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) 1) (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    dist (moment μ n) (testedMoment μ n a) ≤ a := by
  rw [dist_eq_norm, moment_sub_tested μ hμ n a ha]
  have hb : ‖testedMoment μ (n+1) a‖ ≤ 1 := by
    have hbound : ∀ᵐ u ∂μ, ‖resolventMonomial (n+1) a u‖ ≤ 1 := hμ.mono fun u hu =>
      by simpa only [Real.norm_eq_abs, abs_of_nonneg (resolventMonomial_mem (n+1) ha hu).1]
        using (resolventMonomial_mem (n+1) ha hu).2
    simpa only [testedMoment, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hbound
  rw [norm_mul, Real.norm_of_nonneg ha]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hb ha

theorem moments_eq_of_tested_one (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ u ∂ν, u ∈ Icc (0 : ℝ) 1)
    (h : ∀ a : ℝ, 0 < a → testedMoment μ 1 a = testedMoment ν 1 a) :
    ∀ n : ℕ, moment μ n = moment ν n := by
  have hstep (n : ℕ) (hn : ∀ a : ℝ, 0 < a → testedMoment μ n a = testedMoment ν n a) :
      moment μ n = moment ν n := by
    apply eq_of_forall_dist_le
    intro ε hε
    let a := ε/2
    have ha : 0 < a := by dsimp [a]; positivity
    calc
      _ ≤ dist (moment μ n) (testedMoment μ n a) +
          dist (testedMoment μ n a) (moment ν n) := dist_triangle _ _ _
      _ = dist (moment μ n) (testedMoment μ n a) +
          dist (moment ν n) (testedMoment ν n a) := by rw [dist_comm (testedMoment μ n a), hn a ha]
      _ ≤ a + a := add_le_add (moment_dist_le μ hμ n a ha.le) (moment_dist_le ν hν n a ha.le)
      _ = ε := by dsimp [a]; ring
  have hall (n : ℕ) : ∀ a : ℝ, 0 < a →
      testedMoment μ (n+1) a = testedMoment ν (n+1) a := by
    induction n with
    | zero => exact h
    | succ n ih =>
      intro a ha
      have h₁ := moment_sub_tested μ hμ (n+1) a ha.le
      have h₂ := moment_sub_tested ν hν (n+1) a ha.le
      rw [hstep _ ih, ih a ha, h₂] at h₁
      exact (mul_left_cancel₀ ha.ne' h₁).symm
  intro n
  cases n with
  | zero => simp [moment, integral_const]
  | succ n => exact hstep _ (hall n)

theorem eq_of_moments_unit (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ u ∂ν, u ∈ Icc (0 : ℝ) 1)
    (h : ∀ n, moment μ n = moment ν n) :
    μ = ν := by
  have hpoly (p : Polynomial ℝ) :
      Integrable (fun x => p.eval x) μ ∧ Integrable (fun x => p.eval x) ν ∧
        (∫ x, p.eval x ∂μ) = ∫ x, p.eval x ∂ν := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add]
      exact ⟨hp.1.add hq.1, hp.2.1.add hq.2.1, by
        rw [integral_add hp.1 hq.1, integral_add hp.2.1 hq.2.1, hp.2.2, hq.2.2]⟩
    | monomial n c =>
      simp only [eval_monomial]
      exact ⟨(integrable_pow μ hμ n).const_mul c, (integrable_pow ν hν n).const_mul c, by
        rw [integral_const_mul, integral_const_mul]
        exact congrArg (c * ·) (h n)⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun x => f x)
    f.continuous.continuousOn (ε/2) (by positivity)
  have hbound (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
      (hρ : ∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1) (hi : Integrable (fun x => p.eval x) ρ) :
      dist (∫ x, f x ∂ρ) (∫ x, p.eval x ∂ρ) ≤ ε/2 := by
    rw [dist_eq_norm, ← integral_sub (f.integrable ρ) hi]
    have hle : ∀ᵐ x ∂ρ, ‖f x - p.eval x‖ ≤ ε / 2 := hρ.mono fun x hx => by
      simpa only [Real.norm_eq_abs, abs_sub_comm] using (hp x hx).le
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hle
  calc
    _ ≤ dist (∫ x, f x ∂μ) (∫ x, p.eval x ∂μ) +
        dist (∫ x, p.eval x ∂μ) (∫ x, f x ∂ν) := dist_triangle _ _ _
    _ = dist (∫ x, f x ∂μ) (∫ x, p.eval x ∂μ) +
        dist (∫ x, f x ∂ν) (∫ x, p.eval x ∂ν) := by rw [(hpoly p).2.2, dist_comm (∫ x, p.eval x ∂ν)]
    _ ≤ ε/2 + ε/2 := add_le_add (hbound μ hμ (hpoly p).1) (hbound ν hν (hpoly p).2.1)
    _ = ε := by ring

theorem tested_one_map (μ : Measure ℝ) (hμ : ∀ᵐ x ∂μ, 0 ≤ x)
    (a : ℝ) (ha : 0 < a) :
    testedMoment (μ.map compactify) 1 a = ∫ x, 1/(a+1+x) ∂μ := by
  rw [testedMoment, integral_map compactify_measurable.aemeasurable
    (resolventMonomial_measurable 1 a).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hμ] with x hx
  have h1 : 1+x ≠ 0 := by linarith
  have h2 : a+1+x ≠ 0 := by linarith
  have h3 : 1 + a * (1+x)⁻¹ ≠ 0 := by
    have := mul_nonneg ha.le (inv_nonneg.mpr (by linarith : 0 ≤ 1+x))
    linarith
  simp only [resolventMonomial, compactify, pow_one]
  field_simp
  try ring

/-- Equality of Stieltjes transforms for every strictly positive parameter
determines an actual probability on the nonnegative real line. -/
theorem eq_of_resolvent_eq (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (h : ∀ a : ℝ, 0 < a → (∫ x, 1/(a+x) ∂μ) = ∫ x, 1/(a+x) ∂ν) : μ = ν := by
  let : IsProbabilityMeasure (μ.map compactify) :=
    (Measure.isProbabilityMeasure_map_iff compactify_measurable.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (ν.map compactify) :=
    (Measure.isProbabilityMeasure_map_iff compactify_measurable.aemeasurable).mpr inferInstance
  have hm := ae_compactify μ hμ
  have hn := ae_compactify ν hν
  have he : μ.map compactify = ν.map compactify := by
    apply eq_of_moments_unit _ _ hm hn
    apply moments_eq_of_tested_one _ _ hm hn
    intro a ha
    rw [tested_one_map μ hμ a ha, tested_one_map ν hν a ha]
    exact h (a+1) (by positivity)
  have hr := congrArg (fun w : Measure ℝ => w.map recover) he
  rw [Measure.map_map recover_measurable compactify_measurable,
    Measure.map_map recover_measurable compactify_measurable,
    show recover ∘ compactify = id from funext recover_compactify,
    Measure.map_id, Measure.map_id] at hr
  exact hr

#print axioms eq_of_resolvent_eq
end KM.StieltjesMeasureUniqueness
