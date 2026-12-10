module

public import KM.TaylorHeatCancellation

/-! The actual heat Taylor remainder is a finite sum of ordinary Poisson
upper-tail factors at each nonzero spectral coordinate. The expression
before introducing integer powers gives the separate value at spectral
zero, regardless of the presence of an atom there. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial
open scoped BigOperators
namespace KM.ScalingHeatRemainder
open BoundedPaths TaylorKernelRemainder TaylorHeatCancellation SameLevelKernel

/-- Literal weighted source row polynomial, before the heat factor. -/
def rowWeight (E : Environment) (dual : Bool) (x : ℕ) (s : ℝ) : ℂ :=
  (weight (activeRates E.rates dual) x : ℂ) * polyValue E.rates dual x (s : ℂ)

theorem rowWeight_ofReal (E : Environment) (dual : Bool) (x : ℕ) (s : ℝ) :
    rowWeight E dual x s =
      ((weight (activeRates E.rates dual) x * (Q E.rates dual x).eval s : ℝ) : ℂ) := by
  unfold rowWeight polyValue
  have h := (Q E.rates dual x).eval₂_at_apply (algebraMap ℝ ℂ) s
  change (Q E.rates dual x).eval₂ (algebraMap ℝ ℂ) (s : ℂ) =
    (((Q E.rates dual x).eval s : ℝ) : ℂ) at h
  rw [h, Complex.ofReal_mul]

theorem continuous_rowWeight (E : Environment) (dual : Bool) (x : ℕ) :
    Continuous (rowWeight E dual x) := by
  have h : rowWeight E dual x =
      fun s => ((weight (activeRates E.rates dual) x * (Q E.rates dual x).eval s : ℝ) : ℂ) :=
    funext (rowWeight_ofReal E dual x)
  rw [h]
  fun_prop

theorem rowWeight_eq_barP (E : Environment) (l : Level) (x : ℕ) (s : ℝ) :
    rowWeight E l.isDual x s = barP E.rates l x (s : ℂ) := by
  cases h : l.isDual <;> simp [rowWeight, barP, h, activeRates, dualWeight]

/-- Reassembly of the finite monomial expansion with an integer prefactor
at a nonzero spectral coordinate. -/
theorem sum_column_zpow (E : Environment) (dual : Bool) (y : ℕ) (d : ℤ) {s : ℝ}
    (hs : s ≠ 0) :
    (∑ j ∈ Finset.range ((Q E.rates dual y).natDegree+1),
      (s : ℂ)^(d+(j : ℤ)) * ((Q E.rates dual y).coeff j : ℂ)) =
      (s : ℂ)^d * polyValue E.rates dual y (s : ℂ) := by
  rw [polyValue, eval₂_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [zpow_add₀ (Complex.ofReal_ne_zero.mpr hs), zpow_natCast]
  change (s : ℂ)^d * (s : ℂ)^j * ((Q E.rates dual y).coeff j : ℂ) =
    (s : ℂ)^d * (((Q E.rates dual y).coeff j : ℂ) * (s : ℂ)^j)
  ring

/-- The same row factor is used in the exact vertical correction. -/
theorem crossIntegral_eq_integral_rowWeight (E : Environment) (rowDual colDual : Bool)
    (d x y : ℕ) :
    MixedLevelKernel.crossIntegral E rowDual colDual d x y =
      ∫ s, rowWeight E rowDual x s * (s : ℂ)^d * polyValue E.rates colDual y (s : ℂ)
        ∂BoundedSpectralMeasure.activeMeasure E rowDual := rfl

/-- Integer spelling of the vertical correction when the rank difference
is nonnegative, valid as an integral even at spectral zero. -/
theorem crossIntegral_eq_integral_rowWeight_zpow (E : Environment) (rowDual colDual : Bool)
    (A B x y : ℕ) (h : B ≤ A) :
    MixedLevelKernel.crossIntegral E rowDual colDual (A-B) x y =
      ∫ s, rowWeight E rowDual x s * (s : ℂ)^((A : ℤ)-(B : ℤ)) *
        polyValue E.rates colDual y (s : ℂ)
        ∂BoundedSpectralMeasure.activeMeasure E rowDual := by
  rw [crossIntegral_eq_integral_rowWeight, ← Int.ofNat_sub h]
  simp only [zpow_natCast]

private theorem remainder_exp_zero (t : ℝ) (k : ℕ) :
    remainder (fun z : ℂ => Complex.exp ((t : ℂ)*z)) k 0 =
      (t : ℂ)^k / (k.factorial : ℂ) := by
  have he : (fun z : ℂ => Complex.exp ((t : ℂ)*z)) =
      HeatRemainderExpansion.heatFunction (-t) 0 := by
    funext z
    simp [HeatRemainderExpansion.heatFunction]
  rw [he]
  change HeatRemainderExpansion.heatRemainder (-t) 0 k 0 = _
  rw [HeatRemainderExpansion.heatRemainder_zero]
  simp only [Nat.zero_le, ite_true, neg_neg, Nat.sub_zero, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast]

/-- The ordinary upper-tail expression for the unshifted exponential
remainder. This form is also valid at zero and at order zero. -/
theorem exp_remainder_eq_poissonComplement (t s : ℝ) (k : ℕ) :
    Complex.exp (-(t : ℂ)*(s : ℂ)) * (s : ℂ)^k *
      remainder (fun z : ℂ => Complex.exp ((t : ℂ)*z)) k (s : ℂ) =
      ((1 - ∑ i ∈ Finset.range k, Real.exp (-(t*s)) * (t*s)^i / (i.factorial : ℝ) : ℝ) : ℂ) := by
  have h := remainder_decomposition (fun z : ℂ => Complex.exp ((t : ℂ)*z)) k (s : ℂ)
  simp only [remainder_exp_zero] at h
  have hscaled := congrArg (fun z : ℂ => Complex.exp (-(t : ℂ)*(s : ℂ)) * z) h
  change Complex.exp (-(t : ℂ)*(s : ℂ)) * Complex.exp ((t : ℂ)*(s : ℂ)) =
    Complex.exp (-(t : ℂ)*(s : ℂ)) *
      ((∑ i ∈ Finset.range k, (t : ℂ)^i / (i.factorial : ℂ) * (s : ℂ)^i) +
        (s : ℂ)^k * remainder (fun z : ℂ => Complex.exp ((t : ℂ)*z)) k (s : ℂ)) at hscaled
  have hcancel : Complex.exp (-(t : ℂ)*(s : ℂ)) * Complex.exp ((t : ℂ)*(s : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  rw [hcancel, mul_add, Finset.mul_sum] at hscaled
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_natCast]
  have hsum :
      (∑ i ∈ Finset.range k, Complex.exp (-(t : ℂ)*(s : ℂ)) *
        ((t : ℂ)^i / (i.factorial : ℂ) * (s : ℂ)^i)) =
      ∑ i ∈ Finset.range k, Complex.exp (-((t : ℂ)*(s : ℂ))) *
        ((t : ℂ)*(s : ℂ))^i / (i.factorial : ℂ) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, neg_mul]
    ring
  rw [hsum, ← mul_assoc] at hscaled
  linear_combination -hscaled

/-- Exact effect of a column monomial at a nonzero spectral coordinate.
For \(j>B\), the remaining exponential order is zero and the ordinary tail
factor is one. -/
theorem exp_monomial_remainder_eq_poissonComplement (t : ℝ) {s : ℝ} (hs : s ≠ 0)
    (A B j : ℕ) :
    Complex.exp (-(t : ℂ)*(s : ℂ)) * (s : ℂ)^A *
        remainder (fun z : ℂ => z^j * Complex.exp ((t : ℂ)*z)) B (s : ℂ) =
      (s : ℂ)^((A : ℤ)-(B : ℤ)+(j : ℤ)) *
        ((1 - ∑ i ∈ Finset.range (B-j),
          Real.exp (-(t*s)) * (t*s)^i / (i.factorial : ℝ) : ℝ) : ℂ) := by
  have hz : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hd : Differentiable ℂ (fun z : ℂ => Complex.exp ((t : ℂ)*z)) := by fun_prop
  by_cases h : j ≤ B
  · rw [remainder_pow_mul_of_ge hd j B h]
    have hp : (s : ℂ)^A = (s : ℂ)^((A : ℤ)-(B : ℤ)+(j : ℤ)) * (s : ℂ)^(B-j) := by
      rw [← zpow_natCast (s : ℂ) (B-j), ← zpow_add₀ hz, ← zpow_natCast (s : ℂ) A]
      congr 1
      omega
    rw [← exp_remainder_eq_poissonComplement t s (B-j)]
    nth_rw 1 [hp]
    ring
  · have hBj : B ≤ j := by omega
    rw [remainder_pow_mul_of_le hd j B hBj]
    have hp : (s : ℂ)^A * (s : ℂ)^(j-B) = (s : ℂ)^((A : ℤ)-(B : ℤ)+(j : ℤ)) := by
      rw [← zpow_natCast (s : ℂ) A, ← zpow_natCast (s : ℂ) (j-B), ← zpow_add₀ hz]
      congr 1
      omega
    have hcancel : Complex.exp (-(t : ℂ)*(s : ℂ)) * Complex.exp ((t : ℂ)*(s : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
    calc
      _ = ((s : ℂ)^A * (s : ℂ)^(j-B)) *
          (Complex.exp (-(t : ℂ)*(s : ℂ)) * Complex.exp ((t : ℂ)*(s : ℂ))) := by ring
      _ = _ := by simp only [hp, hcancel, Nat.sub_eq_zero_of_le hBj, Finset.range_zero,
        Finset.sum_empty, sub_zero, Complex.ofReal_one]

/-- Exact expansion for an arbitrary real column polynomial, with any
finite cutoff containing its support. -/
theorem exp_polynomial_remainder_eq_poissonComplement (t : ℝ) {s : ℝ} (hs : s ≠ 0)
    (A B : ℕ) (p : Polynomial ℝ) {d : ℕ} (hd : p.natDegree < d) :
    Complex.exp (-(t : ℂ)*(s : ℂ)) * (s : ℂ)^A *
        remainder (fun z : ℂ => Complex.exp ((t : ℂ)*z) * p.eval₂ (algebraMap ℝ ℂ) z) B (s : ℂ) =
      ∑ j ∈ Finset.range d, (s : ℂ)^((A : ℤ)-(B : ℤ)+(j : ℤ)) * (p.coeff j : ℂ) *
        ((1 - ∑ i ∈ Finset.range (B-j),
          Real.exp (-(t*s)) * (t*s)^i / (i.factorial : ℝ) : ℝ) : ℂ) := by
  let F (j : ℕ) (z : ℂ) := (p.coeff j : ℂ) * (z^j * Complex.exp ((t : ℂ)*z))
  have hF (j : ℕ) : Differentiable ℂ (F j) := by
    dsimp [F]
    fun_prop
  have he : (fun z : ℂ => Complex.exp ((t : ℂ)*z) * p.eval₂ (algebraMap ℝ ℂ) z) =
      fun z => ∑ j ∈ Finset.range d, F j z := by
    funext z
    rw [eval₂_eq_sum_range' _ hd, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change Complex.exp ((t : ℂ)*z) * ((p.coeff j : ℂ) * z^j) = _
    dsimp [F]
    ring
  rw [he, remainder_finset_sum _ F (fun j _ => hF j), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold F
  rw [remainder_const_mul_entire
    (show Differentiable ℂ (fun z : ℂ => z^j * Complex.exp ((t : ℂ)*z)) by fun_prop)]
  calc
    _ = (p.coeff j : ℂ) * (Complex.exp (-(t : ℂ)*(s : ℂ)) * (s : ℂ)^A *
        remainder (fun z : ℂ => z^j * Complex.exp ((t : ℂ)*z)) B (s : ℂ)) := by
      dsimp only
      ring
    _ = _ := by rw [exp_monomial_remainder_eq_poissonComplement t hs A B j]; ring

/-- Literal mixed-level heat remainder at every nonzero spectral coordinate,
in the finite Poisson-tail form. -/
theorem remainderIntegrand_eq_poissonComplement (E : Environment) (rowDual colDual : Bool)
    (t : ℝ) (A B x y : ℕ) {s : ℝ} (hs : s ≠ 0) :
    remainderIntegrand E rowDual colDual t A B x y s =
      rowWeight E rowDual x s *
        ∑ j ∈ Finset.range ((Q E.rates colDual y).natDegree+1),
          (s : ℂ)^((A : ℤ)-(B : ℤ)+(j : ℤ)) * ((Q E.rates colDual y).coeff j : ℂ) *
            ((1 - ∑ i ∈ Finset.range (B-j),
              Real.exp (-(t*s)) * (t*s)^i / (i.factorial : ℝ) : ℝ) : ℂ) := by
  unfold remainderIntegrand spectralFactor
  change rowWeight E rowDual x s * Complex.exp (-(t : ℂ)*(s : ℂ)) * (s : ℂ)^A *
    remainder (columnFunction E colDual t y) B (s : ℂ) = _
  rw [mul_assoc (rowWeight E rowDual x s), mul_assoc (rowWeight E rowDual x s)]
  exact congrArg (rowWeight E rowDual x s * ·)
    (exp_polynomial_remainder_eq_poissonComplement t hs A B (Q E.rates colDual y) (Nat.lt_succ_self _))

/-- The literal origin is zero as soon as the row rank is positive. This
keeps an atom at spectral zero in the same exact integrand. -/
@[simp] theorem remainderIntegrand_zero (E : Environment) (rowDual colDual : Bool)
    (t : ℝ) (A B x y : ℕ) (hA : 0 < A) :
    remainderIntegrand E rowDual colDual t A B x y 0 = 0 := by
  simp only [remainderIntegrand, Complex.ofReal_zero, zero_pow hA.ne', mul_zero, zero_mul]

end KM.ScalingHeatRemainder
