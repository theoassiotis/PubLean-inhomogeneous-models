module

public import DetStructures.Biorthogonal.Residue
public import DetStructures.Contour.Series

                                                                              
                                                                              
                                                                            
                                                                           
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric
namespace DetStructures

/-- The contour families are genuinely biorthogonal for every pair of natural
degrees, including both endpoints i=0 and j=0. -/
theorem biorthogonal_hasSum (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R r : ℝ)
    (hC : GoodContours E R r) (i j : ℕ) :
    HasSum (fun x => BO.Psi E t R i x * BO.Phi E t r j x) (if i = j then 1 else 0) := by
  let g (u : ℂ) := Complex.exp ((t : ℂ) * u) / u ^ (j + 1)
  have hg : ContinuousOn g (sphere (0 : ℂ) r) :=
    ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).div
      (continuous_id.pow (j + 1)).continuousOn
      (fun u hu => pow_ne_zero _ (BO.sphere_ne_zero hC.2.1 hu))
  obtain ⟨K, hK⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hg
  let A := max K 0
  have hA : 0 ≤ A := le_max_right _ _
  let f (x : ℕ) (u : ℂ) := BO.birthPower E t i 0 x * p E x u * g u
  have hf (x : ℕ) : ContinuousOn (f x) (sphere (0 : ℂ) r) :=
    (continuousOn_const.mul (BO.p_continuous E x).continuousOn).mul hg
  have hbound (x : ℕ) (u : ℂ) (hu : u ∈ sphere (0 : ℂ) r) :
      ‖f x u‖ ≤ BO.powerMajorant E t r i 0 x * A := by
    have hnu : ‖u‖ ≤ r := le_of_eq (by simpa only [mem_sphere_iff_norm, sub_zero] using hu)
    have hgu : ‖g u‖ ≤ A := (hK u hu).trans (le_max_left _ _)
    dsimp only [f]
    rw [norm_mul]
    exact mul_le_mul (BO.birthPower_p_norm_le E t ht r hC.2.1.le i 0 x hnu) hgu
      (norm_nonneg _) (BO.powerMajorant_nonneg E t ht r hC.2.1.le i 0 x)
  have hpoint (u : ℂ) : HasSum (fun x => f x u) (u ^ i / u ^ (j + 1)) := by
    have hs := (BO.birthPower_p_hasSum E t ht i 0 u).mul_right (g u)
    have he : (u ^ i * Complex.exp (-(t : ℂ) * u) * p E 0 u) * g u = u ^ i / u ^ (j + 1) := by
      have hc : Complex.exp (-(t : ℂ) * u) * Complex.exp ((t : ℂ) * u) = 1 := by
        rw [← Complex.exp_add]
        simp
      simp only [p_zero, mul_one]
      dsimp only [g]
      calc
        _ = u ^ i * (Complex.exp (-(t : ℂ) * u) * Complex.exp ((t : ℂ) * u)) /
            u ^ (j + 1) := by ring
        _ = _ := by rw [hc]; ring
    rw [he] at hs
    exact hs
  have hu := (BO.powerMajorant_summable E t ht r hC.2.1.le i 0).mul_right A
  have hI := (Contour.hasSum_circleIntegral hC.2.1.le hf hu hbound (fun u _ => hpoint u)).mul_left
    (2 * (Real.pi : ℂ) * I)⁻¹
  have hterm (x : ℕ) : (2 * (Real.pi : ℂ) * I)⁻¹ * (∮ u in C(0, r), f x u) =
      BO.birthPower E t i 0 x * BO.Phi E t r j x := by
    have he : f x = fun u => BO.birthPower E t i 0 x *
        (p E x u * Complex.exp ((t : ℂ) * u) / u ^ (j + 1)) := by
      funext u
      dsimp only [f, g]
      ring
    rw [he, circleIntegral.integral_const_mul]
    unfold BO.Phi contour
    ring
  simp only [hterm] at hI
  change HasSum (fun x => BO.birthPower E t i 0 x * BO.Phi E t r j x)
    (contour r (fun u => u ^ i / u ^ (j + 1))) at hI
  rw [BO.contour_monomial_quotient r hC.2.1 i j] at hI
  simpa only [BO.Psi_eq_birthPower E t ht R hC.1] using hI

/-- The pairing series is absolutely convergent, rather than a totalized tsum. -/
theorem biorthogonal_summable_norm (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R r : ℝ)
    (hC : GoodContours E R r) (i j : ℕ) :
    Summable (fun x => ‖BO.Psi E t R i x * BO.Phi E t r j x‖) :=
  (biorthogonal_hasSum E t ht R r hC i j).summable.norm

end DetStructures
