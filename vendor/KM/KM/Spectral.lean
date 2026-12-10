module

public import KM.Geometry
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! §6 and Theorem 1.3, literal formulas (5),(6).
No orthogonality, spectral representation, contour independence, or existence
of the spectral measure is asserted here. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace KM

                                                                    
                                                                          
                                                                           
                                                                             
def polynomials (b d : ℕ → ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.C ((b 0)⁻¹) * (Polynomial.C (b 0 + d 0) - Polynomial.X)
  | n + 2 => Polynomial.C ((b (n + 1))⁻¹) *
      ((Polynomial.C (b (n + 1) + d (n + 1)) - Polynomial.X) * polynomials b d (n + 1) -
        Polynomial.C (d (n + 1)) * polynomials b d n)

def Q (R : Rates) (dual : Bool) : ℕ → Polynomial ℝ :=
  let S := activeRates R dual
  polynomials (fun n => S.birth n) (fun n => S.death n)

/-- The probability orthogonality measure of the reflecting chain, §6.
Integrability is explicit so Lean's total integral cannot fake orthogonality.
Existence and uniqueness are required proof nodes before using this object. -/
def SpectralMeasureSpec (R : Rates) (w : Measure ℝ) : Prop :=
  IsProbabilityMeasure w ∧ w (Set.Iio 0) = 0 ∧
  ∀ i j : ℕ,
    Integrable (fun x => (Q R false i).eval x * (Q R false j).eval x) w ∧
    (∫ x, (Q R false i).eval x * (Q R false j).eval x ∂w) =
      if i = j then (weight R j)⁻¹ else 0

/-- Additional dual determinacy condition imposed in §6. -/
def DualDeterminate (R : Rates) : Prop :=
  (∑' j : ℕ, ENNReal.ofReal (dualWeight R j) *
    (∑ k ∈ Finset.range (j + 1), ENNReal.ofReal (weight R k)) ^ 2) = ∞

/-- d what(x) = x/λ(0) dw(x), §6. An atom at zero is therefore removed.
No equality of the two topological supports is assumed. -/
def dualSpectralMeasure (R : Rates) (w : Measure ℝ) : Measure ℝ :=
  w.withDensity (fun x => ENNReal.ofReal (x / R.birth 0))

def rowMeasure (R : Rates) (w : Measure ℝ) (n : Level) : Measure ℝ :=
  if n.isDual then dualSpectralMeasure R w else w

def polyValue (R : Rates) (dual : Bool) (i : ℕ) (z : ℂ) : ℂ :=
  (Q R dual i).eval₂ (algebraMap ℝ ℂ) z

/-- The row determines both the rate weight and polynomial in bar P. -/
def barP (R : Rates) (n : Level) (i : ℕ) (z : ℂ) : ℂ :=
  (if n.isDual then (dualWeight R i : ℂ) else (weight R i : ℂ)) *
    polyValue R n.isDual i z

/-- The column determines tilde P; it has no π weight. -/
def tildeP (R : Rates) (m : Level) (j : ℕ) (z : ℂ) : ℂ :=
  polyValue R m.isDual j z

/-- A counter-clockwise circle around zero containing the original support
and hence also the dual support. This is a specified choice of C(I). -/
def GoodRadius (w : Measure ℝ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ x ∈ w.support, |x| < r

/-- Literal kernel (5),(6). The sign is plus, the Cauchy denominator is x-u,
and the second term uses n≥m in vertical order. Both exponentials and all
four parity cases are retained. Integrals over all R equal those over I
once the spectral support correspondence has been proved. -/
def kernel (R : Rates) (w : Measure ℝ) (t r : ℝ) (z z' : Point) : ℂ := by
  classical
  let n := z.1
  let m := z'.1
  let ν := rowMeasure R w n
  exact (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    circleIntegral (fun u => ∫ x : ℝ,
      tildeP R m z'.2 u * barP R n z.2 (x : ℂ) *
        ((x : ℂ) ^ n.second / u ^ m.second) *
        (Complex.exp (-(t : ℂ) * x) /
          (((x : ℂ) - u) * Complex.exp (-(t : ℂ) * u))) ∂ν) 0 r +
    if m.height ≤ n.height then
      ∫ x : ℝ, barP R n z.2 (x : ℂ) * (x : ℂ) ^ (n.second - m.second) *
        tildeP R m z'.2 (x : ℂ) ∂ν
    else 0

end KM
