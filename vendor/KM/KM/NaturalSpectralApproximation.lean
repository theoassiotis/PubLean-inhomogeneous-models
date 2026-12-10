module

public import KM.SpectralConstruction
public import KM.BoundedSpectralMeasure
public import KM.BoundedRateLocalization
public import KM.AlternatingGibbsHorizonLocality

/-! Weak approximation by the actual spectral measures of bounded rate
localizations. Local recurrence coefficients identify every eventually exact
polynomial moment. Uniform second moments supply a common weak subsequence,
and higher polynomial moments control unbounded spectral tests along it. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial Filter
open scoped Topology BigOperators
namespace KM.NaturalSpectralApproximation
open BoundedRateLocalization

/-- The whole sequence of canonical bounded spectral measures, in the same
localizations used for the natural half-line path approximation. -/
def approximation (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (M : ℕ) : ProbabilityMeasure ℝ :=
  ⟨BoundedSpectralMeasure.measure (environment R hR hL (M+1)), inferInstance⟩

private theorem polynomials_eq_of_eq_below (b d b' d' : ℕ → ℝ) (n : ℕ)
    (hb : ∀ j < n, b j = b' j) (hd : ∀ j < n, d j = d' j) :
    polynomials b d n = polynomials b' d' n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rw [polynomials_one, polynomials_one, hb 0 (by decide), hd 0 (by decide)]
  | more n ih₀ ih₁ =>
    rw [polynomials_add_two, polynomials_add_two,
      hb (n+1) (by omega), hd (n+1) (by omega),
      ih₀ (fun j hj => hb j (by omega)) (fun j hj => hd j (by omega)),
      ih₁ (fun j hj => hb j (by omega)) (fun j hj => hd j (by omega))]

/-- The first n recurrence steps only use original rates through n,
including the shifted dual birth at n−1 and dual killing at zero. -/
theorem localized_Q_eq (R : Rates) (dual : Bool) (n N : ℕ) (hn : n ≤ N) :
    Q (localizedRates R N) dual n = Q R dual n := by
  unfold Q
  apply polynomials_eq_of_eq_below
  · intro j hj
    cases dual
    · exact localizedRates_birth R N j (Int.natCast_nonneg j) (by omega)
    · exact localizedRates_death R N ((j : ℤ)+1) (by omega) (by omega)
  · intro j hj
    cases dual
    · exact localizedRates_death R N j (Int.natCast_nonneg j) (by omega)
    · exact localizedRates_birth R N j (Int.natCast_nonneg j) (by omega)

/-- The rate weights at a common live site agree for either parity. -/
theorem localized_weight_eq (R : Rates) (dual : Bool) (n N : ℕ) (hn : n ≤ N) :
    weight (activeRates (localizedRates R N) dual) n = weight (activeRates R dual) n := by
  have h := AlternatingGibbsHorizonLocality.weights_eq_local (localizedRates R N) R N
    (fun j hj => localizedRates_birth R N j (Int.natCast_nonneg j) (by omega))
    (fun j hj => localizedRates_death R N j (Int.natCast_nonneg j) (by omega))
    n (Int.natCast_nonneg n) (by omega)
  cases dual
  · exact h.1
  · exact h.2

theorem integrable_approximation_polynomial {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (M : ℕ) (p : Polynomial ℝ) :
    Integrable (fun x => p.eval x) (approximation R hR hL M : Measure ℝ) :=
  integrable_polynomial_of_spectralMeasureSpec (environment R hR hL (M+1)).positive
    (BoundedSpectralMeasure.specification (environment R hR hL (M+1))) p

/-- For every fixed polynomial, the actual bounded spectral integrals
eventually equal its integral against any specified original measure. -/
theorem integral_approximation_polynomial_eventually_eq {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (p : Polynomial ℝ) :
    ∀ᶠ M : ℕ in atTop, (∫ x, p.eval x ∂(approximation R hR hL M : Measure ℝ)) =
      ∫ x, p.eval x ∂w := by
  have hp : p ∈ Submodule.span ℝ (Set.range (PolynomialBasis.basis R hR false)) := by
    rw [(PolynomialBasis.basis R hR false).span_eq]
    trivial
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨n,rfl⟩ := hq
    filter_upwards [eventually_ge_atTop n] with M hn
    simp only [PolynomialBasis.basis_apply]
    let E := environment R hR hL (M+1)
    have hQ : Q E.rates false n = Q R false n := localized_Q_eq R false n (M+1) (by omega)
    have hM := (BoundedSpectralMeasure.specification E).2.2 n 0
    have h := hM.2.trans (hw.2.2 n 0).2.symm
    change (∫ x, (Q R false n).eval x ∂BoundedSpectralMeasure.measure E) =
      ∫ x, (Q R false n).eval x ∂w
    simpa only [hQ, Q_zero, eval_one, mul_one, weight_zero] using h
  | zero => simp
  | add p q hp hq ihp ihq =>
    filter_upwards [ihp,ihq] with M hMp hMq
    simp only [eval_add]
    rw [integral_add (integrable_approximation_polynomial hR hL M p)
      (integrable_approximation_polynomial hR hL M q),
      integral_add (integrable_polynomial_of_spectralMeasureSpec hR hw p)
      (integrable_polynomial_of_spectralMeasureSpec hR hw q), hMp, hMq]
  | smul c p hp ih =>
    filter_upwards [ih] with M hM
    simp only [eval_smul, smul_eq_mul, integral_const_mul, hM]

/-- A polynomial integral has a uniform absolute bound across the entire
sequence, including the finite segment before its exact stabilization. -/
theorem exists_uniform_approximation_integral_bound {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (p : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, |∫ x, p.eval x ∂(approximation R hR hL M : Measure ℝ)| ≤ C := by
  obtain ⟨w,hw⟩ := SpectralConstruction.exists_spectralMeasure hR hL
  obtain ⟨M₀,hM₀⟩ := eventually_atTop.mp (integral_approximation_polynomial_eventually_eq hR hL hw p)
  let f (M : ℕ) := ∫ x, p.eval x ∂(approximation R hR hL M : Measure ℝ)
  let C := |∫ x, p.eval x ∂w| + ∑ M ∈ Finset.range M₀, |f M|
  have hs : 0 ≤ ∑ M ∈ Finset.range M₀, |f M| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C,add_nonneg (abs_nonneg _) hs,?_⟩
  intro M
  by_cases hM : M₀ ≤ M
  · rw [hM₀ M hM]
    exact le_add_of_nonneg_right hs
  · have hm := Finset.mem_range.mpr (lt_of_not_ge hM)
    exact (Finset.single_le_sum (f := fun k => |f k|) (fun k _ => abs_nonneg (f k)) hm).trans
      (le_add_of_nonneg_left (abs_nonneg _))

theorem exists_uniform_approximation_square_bound {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (p : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ,
      Integrable (fun x => p.eval x ^ 2) (approximation R hR hL M : Measure ℝ) ∧
      (∫ x, p.eval x ^ 2 ∂(approximation R hR hL M : Measure ℝ)) ≤ C := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_approximation_integral_bound hR hL (p^2)
  refine ⟨C,hC,fun M => ⟨?_,?_⟩⟩
  · exact (integrable_approximation_polynomial hR hL M (p^2)).congr
      (Eventually.of_forall fun x => eval_pow 2)
  · exact (le_abs_self _).trans (by simpa only [eval_pow] using hbound M)

/-- Every actual weak subsequential limit of the localized probabilities is a
source spectral measure. This step needs no determinacy hypothesis. -/
theorem weak_limit_specification {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {μ : ProbabilityMeasure ℝ} (hweak : Tendsto (approximation R hR hL ∘ φ) atTop (𝓝 μ)) :
    SpectralMeasureSpec R (μ : Measure ℝ) := by
  refine ⟨inferInstance,?_,?_⟩
  · exact WeakMomentCompactness.measure_Iio_zero_of_weak_limit hweak (fun M =>
      (BoundedSpectralMeasure.specification (environment R hR hL (φ M+1))).2.1)
  · intro i j
    obtain ⟨w,hw⟩ := SpectralConstruction.exists_spectralMeasure hR hL
    let p : Polynomial ℝ := Q R false i * Q R false j
    obtain ⟨C,_,hC⟩ := exists_uniform_approximation_square_bound hR hL p
    have he := hφ.tendsto_atTop.eventually (integral_approximation_polynomial_eventually_eq hR hL hw p)
    have h := WeakPolynomialMoments.polynomial_integral_eq_of_eventually_eq hweak p
      (C := C) (Eventually.of_forall fun M => hC (φ M)) he
    simpa only [p,eval_mul,(hw.2.2 i j).2] using h

/-- A single actual subsequence converges weakly to a probability with the
full original spectral specification. All polynomial degrees are retained. -/
theorem exists_weak_subsequence {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine) :
    ∃ μ : ProbabilityMeasure ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (approximation R hR hL ∘ φ) atTop (𝓝 μ) ∧ SpectralMeasureSpec R (μ : Measure ℝ) := by
  obtain ⟨C,_,hC⟩ := exists_uniform_approximation_square_bound hR hL X
  obtain ⟨μ,φ,hφ,hweak⟩ :=
    WeakMomentCompactness.exists_weakly_convergent_subsequence_of_secondMoment_bound
      (approximation R hR hL) (fun M => by simpa only [eval_X] using (hC M).1)
      (C := C) (fun M => by simpa only [eval_X] using (hC M).2)
  exact ⟨μ,φ,hφ,hweak,weak_limit_specification hR hL hφ hweak⟩

/-- Along the same weak subsequence, every exponentially weighted polynomial
integral converges. The bounded exponential extension to the negative axis
is used only to apply the real-line weak limit. Each actual measure is
supported on the nonnegative axis. -/
theorem exponential_polynomial_of_weak_limit {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {μ : ProbabilityMeasure ℝ} (hweak : Tendsto (approximation R hR hL ∘ φ) atTop (𝓝 μ))
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) :
    Integrable (fun x => Real.exp (-t*x) * p.eval x) (μ : Measure ℝ) ∧
      Tendsto (fun M => ∫ x, Real.exp (-t*x) * p.eval x ∂(approximation R hR hL (φ M) : Measure ℝ))
        atTop (𝓝 (∫ x, Real.exp (-t*x) * p.eval x ∂(μ : Measure ℝ))) := by
  let f (x : ℝ) := Real.exp (-t * max x 0) * p.eval x
  have hc : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const))).mul p.continuous
  have hpoint (x : ℝ) : f x ^ 2 ≤ p.eval x ^ 2 := by
    have hE : Real.exp (-t * max x 0) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (le_max_right _ _))
    calc
      f x ^ 2 = Real.exp (-t * max x 0) ^ 2 * p.eval x ^ 2 := mul_pow _ _ 2
      _ ≤ 1 ^ 2 * p.eval x ^ 2 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.exp_pos _).le hE 2) (sq_nonneg _)
      _ = p.eval x ^ 2 := by simp
  obtain ⟨C,_,hC⟩ := exists_uniform_approximation_square_bound hR hL p
  have hi (M : ℕ) : Integrable (fun x => f x ^ 2) (approximation R hR hL (φ M) : Measure ℝ) :=
    (hC (φ M)).1.mono' (hc.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f x))] using hpoint x)
  have hbound (M : ℕ) : (∫ x, f x ^ 2 ∂(approximation R hR hL (φ M) : Measure ℝ)) ≤ C :=
    (integral_mono (hi M) (hC (φ M)).1 hpoint).trans (hC (φ M)).2
  have hm := WeakPolynomialMoments.continuous_moment_of_weak_limit hweak hc hi hbound
  have hcongr {S : Rates} {ν : Measure ℝ} (hν : SpectralMeasureSpec S ν) :
      f =ᵐ[ν] (fun x => Real.exp (-t*x) * p.eval x) := by
    filter_upwards [hν.ae_nonneg] with x hx
    simp [f,max_eq_left hx]
  have hμ := weak_limit_specification hR hL hφ hweak
  refine ⟨hm.2.2.1.congr (hcongr hμ),?_⟩
  rw [← integral_congr_ae (hcongr hμ)]
  apply hm.2.2.2.congr
  intro M
  exact integral_congr_ae (hcongr (BoundedSpectralMeasure.specification (environment R hR hL (φ M+1))))

private theorem integral_exponential_polynomial_dual (R : Rates) (hR : PositiveRates R)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (t : ℝ) (p : Polynomial ℝ) :
    (∫ x, Real.exp (-t*x) * p.eval x ∂dualSpectralMeasure R w) =
      ∫ x, Real.exp (-t*x) * (C (R.birth 0)⁻¹ * X * p).eval x ∂w := by
  rw [integral_dualSpectralMeasure hR hw]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  simp only [eval_mul, eval_C, eval_X, div_eq_mul_inv]
  ring

/-- The same subsequence and the same limiting original measure also give
convergence against its literal x/λ(0) dual density. -/
theorem exponential_polynomial_active_of_weak_limit {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {μ : ProbabilityMeasure ℝ} (hweak : Tendsto (approximation R hR hL ∘ φ) atTop (𝓝 μ))
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) :
    Tendsto (fun M => ∫ x, Real.exp (-t*x) * p.eval x
      ∂BoundedSpectralMeasure.activeMeasure (environment R hR hL (φ M+1)) dual) atTop
      (𝓝 (∫ x, Real.exp (-t*x) * p.eval x
        ∂(if dual then dualSpectralMeasure R (μ : Measure ℝ) else (μ : Measure ℝ)))) := by
  cases dual
  · exact (exponential_polynomial_of_weak_limit hR hL hφ hweak t ht p).2
  · let q := C (R.birth 0)⁻¹ * X * p
    have hμ := weak_limit_specification hR hL hφ hweak
    change Tendsto (fun M => ∫ x, Real.exp (-t*x) * p.eval x
      ∂dualSpectralMeasure (environment R hR hL (φ M+1)).rates
        (BoundedSpectralMeasure.measure (environment R hR hL (φ M+1)))) atTop
        (𝓝 (∫ x, Real.exp (-t*x) * p.eval x ∂dualSpectralMeasure R (μ : Measure ℝ)))
    rw [integral_exponential_polynomial_dual R hR hμ t p]
    apply (exponential_polynomial_of_weak_limit hR hL hφ hweak t ht q).2.congr
    intro M
    let E := environment R hR hL (φ M+1)
    have h0 : E.rates.birth 0 = R.birth 0 := localizedRates_birth R (φ M+1) 0 le_rfl (by positivity)
    change _ = (∫ x, Real.exp (-t*x) * p.eval x ∂dualSpectralMeasure E.rates
      (BoundedSpectralMeasure.measure E))
    rw [integral_exponential_polynomial_dual E.rates E.positive (BoundedSpectralMeasure.specification E) t p,
      h0]
    rfl

#print axioms integral_approximation_polynomial_eventually_eq
#print axioms exists_weak_subsequence
#print axioms exponential_polynomial_active_of_weak_limit
end KM.NaturalSpectralApproximation
