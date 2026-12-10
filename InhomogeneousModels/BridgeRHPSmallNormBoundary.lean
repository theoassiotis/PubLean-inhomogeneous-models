module

public import InhomogeneousModels.BridgeRHPSmallNorm

/-! Bounded boundary projection composed with the actual right jump factor.
The projection is explicit input data; its realization as a Cauchy boundary
projection on the two circles remains a separate analytic construction. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology
namespace InhomogeneousModels.BridgeRHP.SmallNorm

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Multiplication by the jump deviation on the right. -/
def rightMultiply (w : A) : A →L[ℂ] A := (ContinuousLinearMap.mul ℂ A).flip w

@[simp] theorem rightMultiply_apply (w f : A) : rightMultiply w f=f*w := rfl

theorem rightMultiply_norm_le (w : A) : ‖rightMultiply w‖  ≤  ‖w‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) (fun f =>
    (norm_mul_le f w).trans_eq (mul_comm _ _))

/-- The small-norm operator is C_-(f*w), with its boundary projection supplied
as a genuine bounded linear map rather than an assumed solution or limit. -/
def boundaryOperator (P : A →L[ℂ] A) (w : A) : A →L[ℂ] A := P.comp (rightMultiply w)

@[simp] theorem boundaryOperator_apply (P : A →L[ℂ] A) (w f : A) :
    boundaryOperator P w f=P (f*w) := rfl

theorem boundaryOperator_norm_le (P : A →L[ℂ] A) (w : A) :
    ‖boundaryOperator P w‖  ≤  ‖P‖*‖w‖ :=
  (P.opNorm_comp_le (rightMultiply w)).trans
    (mul_le_mul_of_nonneg_left (rightMultiply_norm_le w) (norm_nonneg P))

def density (P : A →L[ℂ] A) (w : A) (h : ‖P‖*‖w‖ < 1) : A :=
  solution (boundaryOperator P w) ((boundaryOperator_norm_le P w).trans_lt h) 1

theorem density_equation (P : A →L[ℂ] A) (w : A) (h : ‖P‖*‖w‖ < 1) :
    density P w h=1+P (density P w h*w) :=
  solution_equation _ _ _

theorem density_unique (P : A →L[ℂ] A) (w : A) (h : ‖P‖*‖w‖ < 1) (u : A)
    (hu : u=1+P (u*w)) : u=density P w h :=
  solution_unique _ _ _ _ hu

theorem density_sub_norm_le_twice (P : A →L[ℂ] A) (w : A) (h : ‖P‖*‖w‖ ≤ 1/2) :
    ‖density P w (by linarith)-1‖  ≤  2*‖P‖*‖w‖*‖(1 : A)‖ := by
  have hT : ‖boundaryOperator P w‖  ≤  1/2 := (boundaryOperator_norm_le P w).trans h
  exact (solution_sub_norm_le_twice (boundaryOperator P w) hT 1).trans (by
    calc
      _  ≤  2*(‖P‖*‖w‖)*‖(1 : A)‖ := by gcongr; exact boundaryOperator_norm_le P w
      _ = _ := by ring)

/-- Exponentially small concrete operators yield uniquely solved boundary
equations and exponentially small errors; convergence is a conclusion. -/
theorem eventually_neumann_estimate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (T : ℕ → Operator E)
    (B q : ℝ) (hB : 0 ≤ B) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hT : ∀ n, ‖T n‖ ≤ B*q^n) (b : E) :
    ∀ᶠ n in atTop, ∃ u : E, u=b+T n u ∧
      (∀ v : E, v=b+T n v → v=u) ∧ ‖u-b‖ ≤ 2*B*‖b‖*q^n := by
  have hlim : Tendsto (fun n : ℕ => B*q^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul B
  have he : ∀ᶠ n in atTop, B*q^n < 1/2 := (tendsto_order.1 hlim).2 (1/2) (by norm_num)
  filter_upwards [he] with n hn
  have ht : ‖T n‖ ≤ 1/2 := (hT n).trans hn.le
  refine ⟨solution (T n) (by linarith) b,solution_equation _ _ _,?_,?_⟩
  · exact fun v hv => solution_unique _ _ _ _ hv
  · exact (solution_sub_norm_le_twice (T n) ht b).trans (by
      calc
        _  ≤  2*(B*q^n)*‖b‖ := by gcongr; exact hT n
        _ = _ := by ring)

end InhomogeneousModels.BridgeRHP.SmallNorm
