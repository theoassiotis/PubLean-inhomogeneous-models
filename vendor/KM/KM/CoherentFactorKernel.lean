module

public import KM.PolynomialTransferDictionary
public import KM.TaylorHeatCancellation
public import KM.KernelGauge

                                                                
                                                                      
                                                                
                                                                     
                           
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Polynomial Complex Filter
open scoped BigOperators
namespace KM.CoherentFactorKernel
open TaylorKernelRemainder FiniteTransferPropagation

/-- The entire multiplier for a polynomial times heat. For (91), the
polynomial is the finite product of its linear factors. -/
def multiplier (t : ℝ) (p : ℝ[X]) (u : ℂ) : ℂ :=
  Complex.exp (-(t : ℂ) * u) * p.eval₂ (algebraMap ℝ ℂ) u

theorem differentiable_multiplier (t : ℝ) (p : ℝ[X]) :
    Differentiable ℂ (multiplier t p) := by
  unfold multiplier
  simp_rw [eval₂_eq_eval_map]
  fun_prop

@[simp] theorem multiplier_zero (t : ℝ) (p : ℝ[X]) :
    multiplier t p 0 = ((p.eval 0 : ℝ) : ℂ) := by
  simp [multiplier, eval₂_at_zero, ← coeff_zero_eq_eval_zero]

/-- The polynomial in the target column divided by the multiplier.
Its Taylor coefficients refer only to its germ at zero. -/
def quotient (R : Rates) (t : ℝ) (p : ℝ[X]) (w : Point) (u : ℂ) : ℂ :=
  tildeP R w.1 w.2 u / multiplier t p u

/-- The unsigned local coefficient underlying (94) and (95). -/
def localCoeff (R : Rates) (t : ℝ) (p : ℝ[X]) (w : Point) (r : ℕ) : ℂ :=
  remainder (quotient R t p w) r 0

/-- The sign is the one from the leading minus sign and
`(-u)^(r+1)` in (94) and (95). -/
def dualBasis (R : Rates) (t : ℝ) (p : ℝ[X]) (w : Point) (r : ℕ) : ℂ :=
  (-1 : ℂ)^r * localCoeff R t p w r

/-- Taylor expansion through order strictly below the column size. -/
def localTruncation (R : Rates) (t : ℝ) (p : ℝ[X]) (w : Point) (u : ℂ) : ℂ :=
  ∑ r ∈ Finset.range w.1.second, localCoeff R t p w r * u^r

theorem differentiable_localTruncation (R : Rates) (t : ℝ) (p : ℝ[X]) (w : Point) :
    Differentiable ℂ (localTruncation R t p w) := by
  unfold localTruncation
  fun_prop

/-- The unsigned version of the row integrand in (79) and (80).
When the index exceeds the row length, the divided difference provides
the removable value at spectral zero. -/
def rowFactor (t : ℝ) (p : ℝ[X]) (N k : ℕ) (u : ℂ) : ℂ :=
  if k ≤ N then u^(N-k) * multiplier t p u
  else remainder (multiplier t p) (k-N) u

theorem differentiable_rowFactor (t : ℝ) (p : ℝ[X]) (N k : ℕ) :
    Differentiable ℂ (rowFactor t p N k) := by
  by_cases hk : k ≤ N
  · have he : rowFactor t p N k = fun u => u^(N-k) * multiplier t p u := by
      funext u
      simp [rowFactor, hk]
    rw [he]
    exact (differentiable_id.pow _).mul (differentiable_multiplier t p)
  · have he : rowFactor t p N k = remainder (multiplier t p) (k-N) := by
      funext u
      simp [rowFactor, hk]
    rw [he]
    exact differentiable_remainder (differentiable_multiplier t p) _

/-- The unsigned spectral pairing, with the weight belonging to the
row site and the polynomial and measure belonging to the row parity. -/
def rowMoment (R : Rates) (w : Measure ℝ) (z : Point) (f : ℂ → ℂ) : ℂ :=
  ∫ x : ℝ, barP R z.1 z.2 (x : ℂ) * f (x : ℂ) ∂rowMeasure R w z.1

/-- Literal signed spectral coefficient (79) or (80) at index
`N-k`. In the negative regime `(-1)^(k-N)` is the same sign as
the negative integer power of `-1`. -/
def signedPsi (R : Rates) (w : Measure ℝ) (t : ℝ) (p : ℝ[X])
    (z : Point) (k : ℕ) : ℂ :=
  (-1 : ℂ)^((z.1.second-k)+(k-z.1.second)) *
    rowMoment R w z (rowFactor t p z.1.second k)

/-- The signed transfer produced by the project’s interlacing
determinants, divided by one wall birth rate for each Up step. -/
def transfer (R : Rates) (z w : Point) : ℂ :=
  (natProduct R z.1.height (w.1.height-z.1.height) z.2 w.2 : ℂ) /
    (R.birth 0 : ℂ)^(w.1.second-z.1.second)

/-- The paper's transfers use `-hatPhi/λ(0)` for each Up step,
so their signs differ by one minus sign for each such step. -/
def paperTransfer (R : Rates) (z w : Point) : ℂ :=
  (-1 : ℂ)^(w.1.second-z.1.second) * transfer R z w

/-- The signed finite formula (99), with local Taylor coefficients from
(94) and (95). Its transfer term appears only in strict vertical order. -/
def paperFiniteKernel (R : Rates) (w : Measure ℝ) (t : ℝ) (p : ℝ[X])
    (z z' : Point) : ℂ :=
  -(if z.1.height < z'.1.height then paperTransfer R z z' else 0) +
    ∑ k ∈ Finset.Icc 1 z'.1.second,
      signedPsi R w t p z k * dualBasis R t p z' (z'.1.second-k)

/-- The same finite formula in the contour normalization. The sign
gauge is proved separately. -/
def finiteKernel (R : Rates) (w : Measure ℝ) (t : ℝ) (p : ℝ[X])
    (z z' : Point) : ℂ :=
  -(if z.1.height < z'.1.height then transfer R z z' else 0) +
    ∑ k ∈ Finset.Icc 1 z'.1.second,
      rowMoment R w z (rowFactor t p z.1.second k) * localCoeff R t p z' (z'.1.second-k)

/-- Literal (97) for a counterclockwise circle around zero. The root
exclusion and support conditions belong to the equality theorem. -/
def contourKernel (R : Rates) (w : Measure ℝ) (t : ℝ) (p : ℝ[X]) (r : ℝ)
    (z z' : Point) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    (∮ u in C(0,r), rowMoment R w z fun x =>
      tildeP R z'.1 z'.2 u * (x^z.1.second / u^z'.1.second) *
        (multiplier t p x / ((x-u) * multiplier t p u))) +
    if z'.1.height ≤ z.1.height then
      rowMoment R w z (fun x => x^(z.1.second-z'.1.second) * tildeP R z'.1 z'.2 x)
    else 0

/-- A good support-enclosing circle on whose closed disk the multiplier
has no zero. The additional field is satisfied by a circle lying strictly
inside every positive factor root. -/
def SeparatedRadius (w : Measure ℝ) (t : ℝ) (p : ℝ[X]) (r : ℝ) : Prop :=
  GoodRadius w r ∧ ∀ u ∈ Metric.closedBall (0 : ℂ) r, multiplier t p u ≠ 0

@[simp] theorem localCoeff_zero (R : Rates) (t : ℝ) (p : ℝ[X]) (w : Point) :
    localCoeff R t p w 0 = tildeP R w.1 w.2 0 / ((p.eval 0 : ℝ) : ℂ) := by
  simp [localCoeff, quotient]

end KM.CoherentFactorKernel
