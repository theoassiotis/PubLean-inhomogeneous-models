module

public import KM.CoherentFactorKernelAlgebra

/-! The normalization of the finite-sum kernel in actual finite
prefix coordinates. This algebra acts on the full closed range
because it evaluates only the Taylor coefficients at zero. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Complex Polynomial
open scoped BigOperators
namespace KM.CoherentFactorKernel
open BoundedPaths TaylorKernelRemainder HeatRemainderExpansion FiniteTransferPropagation
open CountableGibbsCorrelations

theorem sourcePoint_second {d : ℕ} (z : Fin d × ℕ) :
    (sourcePoint z).1.second = z.1.val/2+1 := by
  rw [sourcePoint, ofHeight_second]
  rfl

theorem sourcePoint_isDual {d : ℕ} (z : Fin d × ℕ) :
    (sourcePoint z).1.isDual = WeightedTransferBounds.parity z.1.val :=
  PrefixKernelIdentification.ofHeight_isDual z.1.val

theorem sourcePoint_height {d : ℕ} (z : Fin d × ℕ) :
    (sourcePoint z).1.height = z.1.val := ofHeight_height z.1.val

private theorem transferPart_eq_prefix (E : Environment) {d : ℕ} (z w : Fin d × ℕ) :
    (if z=w then (1 : ℂ) else 0) -
      (if z.1.val ≤ w.1.val then (natProduct E.rates z.1.val (w.1.val-z.1.val) z.2 w.2 : ℂ) else 0) =
    ((E.rates.birth 0 : ℂ)^(z.1.val/2))⁻¹ * (E.rates.birth 0 : ℂ)^(w.1.val/2) *
      -(if (sourcePoint z).1.height < (sourcePoint w).1.height then
          transfer E.rates (sourcePoint z) (sourcePoint w) else 0) := by
  by_cases h : z.1.val < w.1.val
  · have hne : z ≠ w := by
      intro he
      exact (ne_of_lt h) (congrArg (fun x : Fin d × ℕ => x.1.val) he)
    simp only [hne, ite_false, h.le, ite_true, sourcePoint_height, h, zero_sub, transfer,
      sourcePoint_second, Nat.add_sub_add_right]
    change -(natProduct E.rates z.1.val (w.1.val-z.1.val) z.2 w.2 : ℂ) =
      (((E.rates.birth 0 : ℂ) ^ (z.1.val / 2))⁻¹ * (E.rates.birth 0 : ℂ) ^ (w.1.val / 2)) *
        -((natProduct E.rates z.1.val (w.1.val-z.1.val) z.2 w.2 : ℂ) /
          (E.rates.birth 0 : ℂ)^(w.1.val/2-z.1.val/2))
    rw [PrefixKernelIdentification.gauge_factor_up E z.1.val w.1.val h.le]
    have hb : (E.rates.birth 0 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by simpa using (E.positive.birth_nat_pos 0).ne')
    field_simp [hb]
  · have hle : w.1.val ≤ z.1.val := le_of_not_gt h
    simp only [sourcePoint_height, h, ite_false, neg_zero, mul_zero]
    simpa only [Complex.ofReal_sub, apply_ite Complex.ofReal, Complex.ofReal_one,
      Complex.ofReal_zero] using congrArg Complex.ofReal
      (PrefixKernelIdentification.negativePart_down E.rates z w hle)

/-- Exact conjugation and shifted-Taylor normalization of (99) in a
finite original or dual prefix. Here `n+1` is the number of particles
on the terminal row of the prefix. -/
theorem finiteKernel_gauge_eq_prefixExpression (E : Environment) (t : ℝ) (p : ℝ[X])
    (n d : ℕ) (hhi : d ≤ 2*n+2) (z w : Fin d × ℕ) :
    ((E.rates.birth 0 : ℂ)^(z.1.val/2))⁻¹ *
      finiteKernel E.rates (BoundedSpectralMeasure.measure E) t p (sourcePoint z) (sourcePoint w) *
      (E.rates.birth 0 : ℂ)^(w.1.val/2) =
    (if z=w then (1 : ℂ) else 0) -
      (if z.1.val ≤ w.1.val then (natProduct E.rates z.1.val (w.1.val-z.1.val) z.2 w.2 : ℂ) else 0) +
    ((E.rates.birth 0 : ℂ)^(z.1.val/2))⁻¹ * (E.rates.birth 0 : ℂ)^(w.1.val/2) *
      entireMoment E (WeightedTransferBounds.parity z.1.val)
        (remainder (fun u => u^(n-w.1.val/2) * multiplier t p u *
          localTruncation E.rates t p (sourcePoint w) u) (n-z.1.val/2)) z.2 := by
  have hN : (sourcePoint z).1.second ≤ n+1 := by
    rw [sourcePoint_second]
    have := z.1.isLt
    omega
  have hM : (sourcePoint w).1.second ≤ n+1 := by
    rw [sourcePoint_second]
    have := w.1.isLt
    omega
  unfold finiteKernel
  rw [positivePart_eq_shifted E t p _ _ (n+1) hN hM,
    transferPart_eq_prefix E z w]
  have hsite (v : Fin d × ℕ) : (sourcePoint v).2 = v.2 := rfl
  simp only [sourcePoint_second, sourcePoint_isDual, hsite, Nat.add_sub_add_right]
  ring

end KM.CoherentFactorKernel
