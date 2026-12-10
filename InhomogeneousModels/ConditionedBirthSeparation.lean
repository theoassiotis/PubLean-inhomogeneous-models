module

public import InhomogeneousModels.ConditionedBirthGaugeDeterminant
public import InhomogeneousModels.ConditionedEndpointOrder
public import InhomogeneousModels.ConditionedSeparationCore
public import DetStructures.SpectralMoments
public import DetStructures.Path.Continuous.FDD

/-! The exponential-moment version of the pure-birth Poisson comparison
in Section 8, equation (103). -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology NNReal ENNReal
open Set Filter MeasureTheory
namespace InhomogeneousModels.ConditionedBirthSeparation

theorem poisson_power_hasSum_real (u q : ℝ) :
    HasSum (fun n => DetStructures.SM.poissonWeight u n * q ^ n)
      (Real.exp (u * (q-1))) := by
  have h := Complex.hasSum_re (DetStructures.SM.poisson_power_hasSum u (q : ℂ))
  simpa only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, ← Complex.ofReal_exp, Complex.ofReal_re] using h

/-- Uniformization turns a one-step positive moment bound into its exact
continuous exponential bound. All sums are of nonnegative terms. -/
theorem poisson_moment_le {S : Type*} (p : S → S → ℝ)
    (hp : ∀ x, DetStructures.CountingProbability (p x)) {c t q : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t) (hq : 0 ≤ q) (w : S → ℝ≥0∞)
    (hstep : ∀ x, (∑' y, ENNReal.ofReal (p x y) * w y) ≤ ENNReal.ofReal q * w x)
    (x : S) :
    (∑' y, ENNReal.ofReal (DetStructures.poissonEvolution c p t x y) * w y) ≤
      ENNReal.ofReal (Real.exp (c*t*(q-1))) * w x := by
  have hct : 0 ≤ c*t := mul_nonneg hc.le ht
  have hpw (n : ℕ) : 0 ≤ DetStructures.SM.poissonWeight (c*t) n :=
    DetStructures.SM.poissonWeight_nonneg _ hct n
  have hsum := poisson_power_hasSum_real (c*t) q
  calc
    _ = ∑' n : ℕ, ENNReal.ofReal (DetStructures.SM.poissonWeight (c*t) n) *
        (∑' y, ENNReal.ofReal (DetStructures.matrixPower p n x y) * w y) := by
      simp_rw [← DetStructures.Path.ContinuousFDD.poisson_mixture_ofReal p hp c t hct]
      simp_rw [← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro n
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro y
      simp only [DetStructures.SM.poissonWeight, neg_mul]
      ring
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (DetStructures.SM.poissonWeight (c*t) n) *
        ((ENNReal.ofReal q) ^ n * w x) := by
      apply ENNReal.tsum_le_tsum
      intro n
      apply mul_le_mul_right
      have hh := ConditionedSeparation.ennPower_weight_le
        (fun a b => ENNReal.ofReal (p a b)) w (ENNReal.ofReal q) hstep n x
      simpa only [DetStructures.Path.ennPower_eq_ofReal_matrixPower p hp] using hh
    _ = ENNReal.ofReal (Real.exp (c*t*(q-1))) * w x := by
      simp only [← mul_assoc]
      rw [ENNReal.tsum_mul_right]
      congr 1
      simp_rw [← ENNReal.ofReal_pow hq, ← ENNReal.ofReal_mul (hpw _)]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg (hpw n) (pow_nonneg hq n)) hsum.summable, hsum.tsum_eq]

/-- The exact scalar skeleton moment at its inhomogeneous birth rate. -/
theorem birthStep_moment (b : Rates) {r : ℝ} (hr : 0 ≤ r) (x : ℕ) :
    (∑' y, ENNReal.ofReal (DetStructures.birthStep b.toDetEnvironment x y) * ENNReal.ofReal (r ^ y)) =
      ENNReal.ofReal ((1 + b.atSite x / (b.upper+1) * (r-1)) * r ^ x) := by
  have hc : 0 < b.upper+1 := by linarith [b.upper_pos]
  have hp : 0 ≤ b.atSite x / (b.upper+1) := div_nonneg (b.atSite_pos x).le hc.le
  have hp₁ : b.atSite x / (b.upper+1) ≤ 1 :=
    (div_le_one hc).mpr ((b.atSite_le_upper x).trans (by linarith))
  have hxs : x ≠ x+1 := by omega
  rw [tsum_eq_sum (s := ({x,x+1} : Finset ℕ))]
  · rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hxs), Finset.sum_singleton]
    simp only [DetStructures.birthStep, Rates.toDetEnvironment, DetStructures.delta,
      ite_true, ite_eq_right hxs, ite_eq_right (Ne.symm hxs), mul_one, mul_zero, add_zero, zero_add]
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hp₁), ← ENNReal.ofReal_mul hp,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hp₁) (pow_nonneg hr _))
        (mul_nonneg hp (pow_nonneg hr _))]
    congr 1
    rw [pow_succ]
    ring
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    simp [DetStructures.birthStep, DetStructures.delta, Ne.symm hy.1, Ne.symm hy.2]

/-- The actual single-particle endpoint moment, with any homogeneous rate
bound producing the displayed nonnegative skeleton multiplier. -/
theorem birthMass_moment_le (b : Rates) {r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hsite : ∀ x, 1 + b.atSite x / (b.upper+1) * (r-1) ≤ q) (t : ℝ≥0) (x : ℕ) :
    (∑' y, ENNReal.ofReal (birthMass b t x y) * ENNReal.ofReal (r ^ y)) ≤
      ENNReal.ofReal (Real.exp ((b.upper+1)*(t : ℝ)*(q-1)) * r ^ x) := by
  have hc : 0 < b.upper+1 := by linarith [b.upper_pos]
  have h := poisson_moment_le (DetStructures.birthStep b.toDetEnvironment)
    (DetStructures.birthStep_countingProbability b.toDetEnvironment) hc t.property hq
    (fun y => ENNReal.ofReal (r^y)) (fun x => by
      rw [birthStep_moment b hr x, ← ENNReal.ofReal_mul hq]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hsite x) (pow_nonneg hr x))) x
  change (∑' y, ENNReal.ofReal (DetStructures.birth b.toDetEnvironment t x y) * ENNReal.ofReal (r ^ y)) ≤ _ at h
  simp_rw [detBirth_eq_birthMass b t t.property] at h
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le] at h
  exact h


/-- Domination by a homogeneous faster Poisson clock. -/
theorem birthMass_forward_moment_le (b : Rates) {U r : ℝ} (hU : ∀ x, b.atSite x ≤ U)
    (hr : 1 ≤ r) (t : ℝ≥0) (x : ℕ) :
    (∑' y, ENNReal.ofReal (birthMass b t x y) * ENNReal.ofReal (r ^ y)) ≤
      ENNReal.ofReal (Real.exp ((t : ℝ) * U * (r-1)) * r ^ x) := by
  let c := b.upper+1
  have hc : 0 < c := by dsimp [c]; linarith [b.upper_pos]
  have hU₀ : 0 ≤ U := (b.atSite_pos 0).le.trans (hU 0)
  let q := 1 + U/c*(r-1)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hsite (u : ℕ) : 1 + b.atSite u / (b.upper+1)*(r-1) ≤ q := by
    have hh := mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hc).mpr (hU u)) (sub_nonneg.mpr hr)
    dsimp [q,c] at hh ⊢
    linarith
  have h := birthMass_moment_le b (zero_le_one.trans hr) hq hsite t x
  have he : (b.upper+1)*(t : ℝ)*(q-1) = (t : ℝ)*U*(r-1) := by
    change c * (t : ℝ) * (q-1) = _
    dsimp only [q]
    field_simp [hc.ne']
    ring
  rw [he] at h
  exact h

/-- Domination from below by a homogeneous slower Poisson clock. -/
theorem birthMass_reciprocal_moment_le (b : Rates) {L r : ℝ} (hL₀ : 0 ≤ L)
    (hL : ∀ x, L ≤ b.atSite x) (hr : 1 < r) (t : ℝ≥0) (x : ℕ) :
    (∑' y, ENNReal.ofReal (birthMass b t x y) * ENNReal.ofReal ((r⁻¹) ^ y)) ≤
      ENNReal.ofReal (Real.exp ((t : ℝ) * L * (r⁻¹-1)) * (r⁻¹) ^ x) := by
  let c := b.upper+1
  have hc : 0 < c := by dsimp [c]; linarith [b.upper_pos]
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hrinv₀ : 0 ≤ r⁻¹ := inv_nonneg.mpr hr₀.le
  have hrinv₁ : r⁻¹ ≤ 1 := (inv_le_one₀ hr₀).mpr hr.le
  have hLc : L ≤ c := (hL 0).trans ((b.atSite_le_upper 0).trans (by dsimp [c]; linarith))
  have hp₀ : 0 ≤ L/c := div_nonneg hL₀ hc.le
  have hp₁ : L/c ≤ 1 := (div_le_one hc).mpr hLc
  let q := 1 + L/c*(r⁻¹-1)
  have hq : 0 ≤ q := by
    have hh := add_nonneg (sub_nonneg.mpr hp₁) (mul_nonneg hp₀ hrinv₀)
    dsimp [q]
    nlinarith
  have hsite (u : ℕ) : 1 + b.atSite u / (b.upper+1)*(r⁻¹-1) ≤ q := by
    have hh := mul_le_mul_of_nonpos_right ((div_le_div_iff_of_pos_right hc).mpr (hL u))
      (sub_nonpos.mpr hrinv₁)
    dsimp [q,c] at hh ⊢
    linarith
  have h := birthMass_moment_le b hrinv₀ hq hsite t x
  have he : (b.upper+1)*(t : ℝ)*(q-1) = (t : ℝ)*L*(r⁻¹-1) := by
    change c * (t : ℝ) * (q-1) = _
    dsimp only [q]
    field_simp [hc.ne']
    ring
  rw [he] at h
  exact h

end InhomogeneousModels.ConditionedBirthSeparation
