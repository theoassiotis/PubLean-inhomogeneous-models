module
public import DetStructures.KernelAssembly.Algebra

/-! Literal integer-degree Psi contours and finite contour algebra for the
Section 3.2 Eynard--Mehta kernel. This module makes no correlation claim. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric
open scoped BigOperators
namespace DetStructures.KA

def PsiZ (E : Environment) (t R : ℝ) (i : ℤ) (x : ℕ) : ℂ :=
  -(E.rate x : ℂ)⁻¹ * contour R (fun w => psi E x w * w ^ i * Complex.exp (-(t : ℂ) * w))

theorem PsiZ_natCast (E : Environment) (t R : ℝ) (i x : ℕ) :
    PsiZ E t R (i : ℤ) x = BO.Psi E t R i x := by
  simp only [PsiZ, BO.Psi, zpow_natCast]

def outerFactor (E : Environment) (t : ℝ) (x : ℕ) (i : ℤ) (w : ℂ) : ℂ :=
  psi E x w * w ^ i * Complex.exp (-(t : ℂ) * w)

def innerFactor (E : Environment) (t : ℝ) (x j : ℕ) (u : ℂ) : ℂ :=
  p E x u * Complex.exp ((t : ℂ) * u) / u ^ (j + 1)

theorem outerFactor_integrable (E : Environment) (t R : ℝ) (hR : E.upper < R)
    (x : ℕ) (i : ℤ) : CircleIntegrable (outerFactor E t x i) 0 R := by
  have hz : ContinuousOn (fun w : ℂ => w ^ i) (sphere (0 : ℂ) R) :=
    continuous_id.continuousOn.zpow₀ i (fun w hw => Or.inl (BO.sphere_ne_zero (E.upper_pos.trans hR) hw))
  exact (((BO.psi_continuousOn E (BO.outerCircle E R hR) x).mul hz).mul
    (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).circleIntegrable
      (E.upper_pos.trans hR).le

theorem innerFactor_integrable (E : Environment) (t r : ℝ) (hr : 0 < r)
    (x j : ℕ) : CircleIntegrable (innerFactor E t x j) 0 r := by
  exact (((BO.p_continuous E x).continuousOn.mul
    (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).div
    (continuous_id.pow (j + 1)).continuousOn
    (fun u hu => pow_ne_zero _ (BO.sphere_ne_zero hr hu))).circleIntegrable hr.le

theorem contour_mul_const (r : ℝ) (f : ℂ → ℂ) (a : ℂ) :
    contour r (fun w => f w * a) = contour r f * a := by
  simp only [mul_comm _ a, CV.contour_const_mul]

end DetStructures.KA
