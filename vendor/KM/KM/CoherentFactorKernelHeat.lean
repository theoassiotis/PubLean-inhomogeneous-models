module

public import KM.CoherentFactorContourIdentification

                                                                  
                                                                     
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial Complex
namespace KM.CoherentFactorKernel

@[simp] theorem multiplier_one (t : ℝ) (u : ℂ) :
    multiplier t (1 : ℝ[X]) u = Complex.exp (-(t : ℂ)*u) := by
  simp [multiplier]

theorem separatedRadius_one {w : Measure ℝ} (t r : ℝ) :
    SeparatedRadius w t 1 r ↔ GoodRadius w r := by
  constructor
  · exact And.left
  · intro hg
    exact ⟨hg, fun u _ => by simp⟩

theorem contourKernel_one (R : Rates) (w : Measure ℝ) (t r : ℝ) (z z' : Point) :
    contourKernel R w t 1 r z z' = KM.kernel R w t r z z' := by
  classical
  unfold contourKernel KM.kernel rowMoment
  simp only [multiplier_one]
  have h (u x : ℂ) : barP R z.1 z.2 x *
      (tildeP R z'.1 z'.2 u * (x^z.1.second / u^z'.1.second) *
        (Complex.exp (-(t : ℂ)*x) / ((x-u)*Complex.exp (-(t : ℂ)*u)))) =
      tildeP R z'.1 z'.2 u * barP R z.1 z.2 x * (x^z.1.second/u^z'.1.second) *
        (Complex.exp (-(t : ℂ)*x) / ((x-u)*Complex.exp (-(t : ℂ)*u))) := by ring
  simp_rw [h]
  simp only [mul_assoc]

theorem finiteKernel_one (E : BoundedPaths.Environment) (t : ℝ) (z w : Point) {r : ℝ}
    (hr : GoodRadius (BoundedSpectralMeasure.measure E) r) :
    finiteKernel E.rates (BoundedSpectralMeasure.measure E) t 1 z w =
      KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r z w := by
  rw [finiteKernel_eq_contourKernel E t 1 z w ((separatedRadius_one t r).2 hr), contourKernel_one]

end KM.CoherentFactorKernel
