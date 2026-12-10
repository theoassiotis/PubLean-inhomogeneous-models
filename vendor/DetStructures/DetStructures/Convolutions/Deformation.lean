module
public import DetStructures.KernelAssembly

/-! Integer-degree Psi is independent of the enclosing circle. Only the
literal rational/exponential integrand and the Cauchy annulus theorem are used. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric
namespace DetStructures.CV

theorem outside_ne_rate (E : Environment) {w : ℂ} (hw : E.upper < ‖w‖) (k : ℕ) :
    w ≠ (E.rate k : ℂ) := by
  intro he
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (E.rate_pos k)] at hw
  exact (not_lt_of_ge (E.le_upper k)) hw

theorem outerFactor_differentiableAt (E : Environment) (t : ℝ) (x : ℕ) (i : ℤ)
    {w : ℂ} (hw : E.upper < ‖w‖) : DifferentiableAt ℂ (KA.outerFactor E t x i) w := by
  have hwn : w ≠ 0 := by intro he; rw [he, norm_zero] at hw; exact (not_lt_of_ge E.upper_pos.le) hw
  have hp : p E (x + 1) w ≠ 0 := by
    rw [p_eq_contour_rho]
    exact Contour.rho_ne_zero E.rate _ w E.rate_ne_zero (outside_ne_rate E hw)
  have hpsi : DifferentiableAt ℂ (psi E x) w := by
    have he : psi E x = fun v => (p E (x + 1) v)⁻¹ := funext (psi_eq_inv_p E x)
    rw [he]
    exact (p_differentiable E (x + 1) w).inv hp
  have hz : DifferentiableAt ℂ (fun v : ℂ => v ^ i) w := differentiableAt_id.zpow (Or.inl hwn)
  exact (hpsi.mul hz).mul
    (Complex.differentiable_exp.differentiableAt.comp w (differentiableAt_const _ |>.mul differentiableAt_id))

theorem PsiZ_radius_mono (E : Environment) (t R S : ℝ) (hR : E.upper < R) (hRS : R ≤ S)
    (i : ℤ) (x : ℕ) : KA.PsiZ E t S i x = KA.PsiZ E t R i x := by
  have hd (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) S \ ball (0 : ℂ) R) :
      DifferentiableAt ℂ (KA.outerFactor E t x i) w := by
    apply outerFactor_differentiableAt E t x i
    have hn : R ≤ ‖w‖ := by simpa only [mem_ball_zero_iff, not_lt] using hw.2
    exact hR.trans_le hn
  have hh := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    (E.upper_pos.trans hR) hRS (Set.countable_empty (α := ℂ))
    (fun w hw => (hd w hw).continuousAt.continuousWithinAt)
    (fun w hw => hd w ⟨ball_subset_closedBall hw.1.1, fun hb => hw.1.2 (ball_subset_closedBall hb)⟩)
  unfold KA.PsiZ contour
  exact congrArg (fun z : ℂ => -(E.rate x : ℂ)⁻¹ * ((2 * (Real.pi : ℂ) * I)⁻¹ * z)) hh

/-- Circle independence includes negative integer degrees. -/
theorem PsiZ_radius (E : Environment) (t R S : ℝ) (hR : E.upper < R) (hS : E.upper < S)
    (i : ℤ) (x : ℕ) : KA.PsiZ E t R i x = KA.PsiZ E t S i x := by
  rcases le_total R S with h | h
  · exact (PsiZ_radius_mono E t R S hR h i x).symm
  · exact PsiZ_radius_mono E t S R hS h i x

end DetStructures.CV
