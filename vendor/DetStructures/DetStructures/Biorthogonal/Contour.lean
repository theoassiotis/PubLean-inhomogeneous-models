module

public import DetStructures.Biorthogonal.Power
public import DetStructures.BirthContour

/-! The actual contour families (33), (35), arXiv:1910.09500v3. The outer
family is identified with finite applications of the negative birth generator;
this establishes its relation to the actual transition law before summation. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric
namespace DetStructures.BO

def Psi (E : Environment) (t R : ℝ) (i x : ℕ) : ℂ :=
  -(E.rate x : ℂ)⁻¹ * contour R (fun w => psi E x w * w ^ i * Complex.exp (-(t : ℂ) * w))

def Phi (E : Environment) (t r : ℝ) (j x : ℕ) : ℂ :=
  contour r (fun u => p E x u * Complex.exp ((t : ℂ) * u) / u ^ (j + 1))

def outerCircle (E : Environment) (R : ℝ) (hR : E.upper < R) : Contour.RateCircle E.rate where
  center := 0
  radius := R
  radius_pos := E.upper_pos.trans hR
  rate_inside k := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (E.rate_pos k)]
    exact (E.le_upper k).trans_lt hR

theorem p_continuous (E : Environment) (l : ℕ) : Continuous (p E l) := by
  have he : p E l = Contour.rho E.rate l := funext (p_eq_contour_rho E l)
  rw [he]
  exact (Contour.rho_differentiable E.rate l).continuous

theorem psi_continuousOn (E : Environment) (C : Contour.RateCircle E.rate) (x : ℕ) :
    ContinuousOn (psi E x) (sphere C.center C.radius) := by
  have he : psi E x = fun w => (p E (x + 1) w)⁻¹ := funext (psi_eq_inv_p E x)
  rw [he]
  apply (p_continuous E (x + 1)).continuousOn.inv₀
  intro w hw
  rw [p_eq_contour_rho]
  exact C.rho_ne_zero E.rate_ne_zero (x + 1) hw

theorem power_integrand_continuousOn (E : Environment) (C : Contour.RateCircle E.rate)
    (t : ℝ) (i l x : ℕ) :
    ContinuousOn (fun w => psi E x w * w ^ i * p E l w * Complex.exp (-(t : ℂ) * w))
      (sphere C.center C.radius) := by
  have he : Continuous (fun w : ℂ => Complex.exp (-(t : ℂ) * w)) :=
    Complex.continuous_exp.comp (continuous_const.mul continuous_id)
  exact (((psi_continuousOn E C x).mul (continuous_id.pow i).continuousOn).mul
    (p_continuous E l).continuousOn).mul he.continuousOn

theorem birth_contour_radius (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R : ℝ)
    (hR : E.upper < R) (l x : ℕ) :
    (birth E t l x : ℂ) = -(E.rate x : ℂ)⁻¹ * contour R
      (fun w => psi E x w * p E l w * Complex.exp (-(t : ℂ) * w)) := by
  rw [birth_eq_contourKernel E (outerCircle E R hR) t ht l x]
  unfold Contour.kernel contour
  have he : (fun w => Contour.rho E.rate l w / Contour.rho E.rate (x + 1) w *
      Complex.exp (-(t : ℂ) * w)) =
      (fun w => psi E x w * p E l w * Complex.exp (-(t : ℂ) * w)) := by
    funext w
    rw [psi_eq_inv_p, p_eq_contour_rho, p_eq_contour_rho]
    ring
  rw [he, mul_assoc]
  rfl

/-- Finite generator powers equal their genuine outer-circle integrals. -/
theorem birthPower_contour (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R : ℝ)
    (hR : E.upper < R) (i l x : ℕ) :
    birthPower E t i l x = -(E.rate x : ℂ)⁻¹ * contour R
      (fun w => psi E x w * w ^ i * p E l w * Complex.exp (-(t : ℂ) * w)) := by
  induction i generalizing l with
  | zero => simpa only [birthPower, pow_zero, mul_one] using birth_contour_radius E t ht R hR l x
  | succ i ih =>
    have h₀ := (power_integrand_continuousOn E (outerCircle E R hR) t i l x).circleIntegrable
      (outerCircle E R hR).radius_pos.le
    have h₁ := (power_integrand_continuousOn E (outerCircle E R hR) t i (l + 1) x).circleIntegrable
      (outerCircle E R hR).radius_pos.le
    change CircleIntegrable (fun w => psi E x w * w ^ i * p E l w * Complex.exp (-(t : ℂ) * w)) 0 R at h₀
    change CircleIntegrable (fun w => psi E x w * w ^ i * p E (l + 1) w * Complex.exp (-(t : ℂ) * w)) 0 R at h₁
    have he : (fun w => psi E x w * w ^ (i + 1) * p E l w * Complex.exp (-(t : ℂ) * w)) =
        (fun w => (E.rate l : ℂ) *
          (psi E x w * w ^ i * p E l w * Complex.exp (-(t : ℂ) * w) -
           psi E x w * w ^ i * p E (l + 1) w * Complex.exp (-(t : ℂ) * w))) := by
      funext w
      calc
        _ = psi E x w * w ^ i * (w * p E l w) * Complex.exp (-(t : ℂ) * w) := by
          rw [pow_succ]
          ring
        _ = _ := by rw [p_mul_parameter]; ring
    change (E.rate l : ℂ) * (birthPower E t i l x - birthPower E t i (l + 1) x) = _
    rw [ih l, ih (l + 1)]
    unfold contour
    rw [he, circleIntegral.integral_const_mul, circleIntegral.integral_sub h₀ h₁]
    ring

/-- This is the source family, not a replacement definition by generator powers. -/
theorem Psi_eq_birthPower (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R : ℝ)
    (hR : E.upper < R) (i x : ℕ) : Psi E t R i x = birthPower E t i 0 x := by
  rw [birthPower_contour E t ht R hR i 0 x]
  simp only [Psi, p_zero, mul_one]

end DetStructures.BO
