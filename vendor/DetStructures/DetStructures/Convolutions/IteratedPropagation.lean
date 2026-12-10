module
public import DetStructures.Convolutions.Propagation

/-! Iterated source Lemma 3.4 for the actual finite spatial convolution powers.
The actual natural-degree Psi spectral moment and its summable compact bound
justify direct termwise integration. No nested convolution interchange or
negative-degree moment assumption is used. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric
namespace DetStructures.CV

/-- A genuine k-step propagation sum, including k=0 and negative output degree. -/
theorem spatialConvolution_Psi_hasSum (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) (k i y : ℕ) :
    HasSum (fun x => (spatialConvolution E k y x : ℂ) * BO.Psi E t R i x)
      (KA.PsiZ E t R ((i : ℤ) - (k : ℤ)) y) := by
  have hRp : 0 < R := E.upper_pos.trans hR
  let g (w : ℂ) := psi E y w / w ^ k
  have hg : ContinuousOn g (sphere (0 : ℂ) R) :=
    (BO.psi_continuousOn E (BO.outerCircle E R hR) y).div (continuous_id.pow k).continuousOn
      (fun w hw => pow_ne_zero k (BO.sphere_ne_zero hRp hw))
  obtain ⟨K, hK⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hg
  let A := max K 0
  have hA : 0 ≤ A := le_max_right _ _
  let f (x : ℕ) (w : ℂ) := (BO.Psi E t R i x * p E x w) * g w
  have hf (x : ℕ) : ContinuousOn (f x) (sphere (0 : ℂ) R) :=
    (continuousOn_const.mul (BO.p_continuous E x).continuousOn).mul hg
  have hs := (BO.powerMajorant_summable E t ht R hRp.le i 0).mul_right A
  have hb (x : ℕ) (w : ℂ) (hw : w ∈ sphere (0 : ℂ) R) :
      ‖f x w‖ ≤ BO.powerMajorant E t R i 0 x * A := by
    have hwR : ‖w‖ ≤ R := le_of_eq (by simpa only [mem_sphere_iff_norm, sub_zero] using hw)
    have hga : ‖g w‖ ≤ A := (hK w hw).trans (le_max_left _ _)
    have hxp : ‖BO.Psi E t R i x * p E x w‖ ≤ BO.powerMajorant E t R i 0 x := by
      rw [BO.Psi_eq_birthPower E t ht R hR]
      exact BO.birthPower_p_norm_le E t ht R hRp.le i 0 x hwR
    change ‖(BO.Psi E t R i x * p E x w) * g w‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul hxp hga (norm_nonneg _) (BO.powerMajorant_nonneg E t ht R hRp.le i 0 x)
  have hp (w : ℂ) : HasSum (fun x => f x w) ((w ^ i * Complex.exp (-(t : ℂ) * w)) * g w) := by
    have hh := (BO.birthPower_p_hasSum E t ht i 0 w).mul_right (g w)
    simpa only [f, BO.Psi_eq_birthPower E t ht R hR, p_zero, mul_one] using hh
  have hI := ((Contour.hasSum_circleIntegral hRp.le hf hs hb (fun w _ => hp w)).mul_left
    (2 * (Real.pi : ℂ) * I)⁻¹).mul_left (-(E.rate y : ℂ)⁻¹)
  have hterm (x : ℕ) : -(E.rate y : ℂ)⁻¹ * ((2 * (Real.pi : ℂ) * I)⁻¹ * (∮ w in C(0, R), f x w)) =
      (spatialConvolution E k y x : ℂ) * BO.Psi E t R i x := by
    change -(E.rate y : ℂ)⁻¹ * contour R (f x) = _
    have he : f x = fun w => BO.Psi E t R i x * (psi E y w * p E x w / w ^ k) := by
      funext w
      dsimp only [f, g]
      ring
    rw [he, contour_const_mul, spatialConvolution_contour E R hR k y x]
    ring
  simp only [hterm] at hI
  have hvalue : -(E.rate y : ℂ)⁻¹ * ((2 * (Real.pi : ℂ) * I)⁻¹ *
      (∮ w in C(0, R), (w ^ i * Complex.exp (-(t : ℂ) * w)) * g w)) =
      KA.PsiZ E t R ((i : ℤ) - (k : ℤ)) y := by
    change -(E.rate y : ℂ)⁻¹ * contour R (fun w => (w ^ i * Complex.exp (-(t : ℂ) * w)) * g w) = _
    unfold KA.PsiZ
    congr 1
    apply contour_congr hRp.le
    intro w hw
    have hn := BO.sphere_ne_zero hRp hw
    dsimp only [g]
    rw [zpow_sub₀ hn, zpow_natCast, zpow_natCast]
    ring
  rw [hvalue] at hI
  exact hI

/-- The iterated propagation series is absolutely convergent. -/
theorem spatialConvolution_Psi_summable_norm (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) (k i y : ℕ) :
    Summable (fun x => ‖(spatialConvolution E k y x : ℂ) * BO.Psi E t R i x‖) :=
  (spatialConvolution_Psi_hasSum E t ht R hR k i y).summable.norm

end DetStructures.CV
