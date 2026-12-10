module

public import InhomogeneousModels.PackedKernelBirth
public import DetStructures.Convolutions.Spatial

@[expose] public section

open Metric

noncomputable section

namespace InhomogeneousModels

/-- Lemma 7.4 for the literal strict spatial convolution and any contour
winding once around the rates and zero. The sign is the sign of φ. -/
theorem spatialConvolution_integral {a : Rates} {C : Contour}
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (h0 : (0 : ℂ) ∈ C.inside)
    (k y x : ℕ) :
    (DetStructures.CV.spatialConvolution a.toDetEnvironment (k + 1) y x : ℂ) =
      -(a.atSite y : ℂ)⁻¹ * C.integral (fun w => p a x w / (p a (y + 1) w * w ^ (k + 1))) := by
  let R := a.upper + 1
  have hR : a.upper < R := by dsimp [R]; linarith
  have hpos : 0 < R := a.upper_pos.trans hR
  let D := circleContour 0 R hpos
  have hD (j : ℕ) : (a.atSite j : ℂ) ∈ D.inside := by
    rw [show D = circleContour 0 R hpos from rfl, circleContour_inside, mem_ball_zero_iff,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (a.atSite_pos j)]
    exact (a.le_upper j).trans_lt hR
  have h0D : (0 : ℂ) ∈ D.inside := by
    rw [show D = circleContour 0 R hpos from rfl, circleContour_inside]
    exact mem_ball_self hpos
  have h := DetStructures.CV.spatialConvolution_contour a.toDetEnvironment R hR (k + 1) y x
  simp_rw [detContour_eq_circle R hpos, detP_eq a, detPsi_eq a] at h
  change _ = -(a.atSite y : ℂ)⁻¹ * D.integral _ at h
  rw [h, C.integral_div_rate_pow_eq_of_entire D a hC hD h0 h0D (y + 1) (k + 1)
    (differentiable_p a x)]
  congr 1
  apply congrArg D.integral
  funext w
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end InhomogeneousModels
