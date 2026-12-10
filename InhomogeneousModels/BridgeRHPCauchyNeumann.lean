module

public import InhomogeneousModels.BridgeRHPCauchyProjection
public import InhomogeneousModels.BridgeRHPSmallNormBoundary
public import Mathlib.Analysis.Normed.Operator.Prod

/-! The actual bounded boundary operator for opposing triangular jumps on
the two contours of Proposition 13.16, Step 4. No singular self-circle
boundary operator is needed. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set
namespace InhomogeneousModels.BridgeRHP.Cauchy

open SmallNorm

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable {r R : ℝ}

abbrev TracePair (A : Type*) [TopologicalSpace A] (r R : ℝ) :=
  Trace A r × Trace A R

/-- If the inner jump modifies only the second block column and the outer
jump only the first, the unknown traces enter at the opposite circles. -/
def crossSystem (hr : 0 ≤ r) (h : r < R) (wInner : Trace A r) (wOuter : Trace A R) :
    TracePair A r R →L[ℂ] TracePair A r R :=
  (((cross (hr.trans h.le) h.ne').comp (rightMultiply wOuter)).comp
    (ContinuousLinearMap.snd ℂ (Trace A r) (Trace A R))).prod
  (((cross hr h.ne).comp (rightMultiply wInner)).comp
    (ContinuousLinearMap.fst ℂ (Trace A r) (Trace A R)))

omit [CompleteSpace A] in
theorem crossSystem_apply (hr : 0 ≤ r) (h : r < R)
    (wInner : Trace A r) (wOuter : Trace A R) (v : TracePair A r R) :
    crossSystem hr h wInner wOuter v =
      (cross (hr.trans h.le) h.ne' (v.2 * wOuter),
        cross hr h.ne (v.1 * wInner)) := rfl

/-- Explicit norm bound for the actual separated-contour operator. -/
def crossSystemBound (wInner : Trace A r) (wOuter : Trace A R) : ℝ :=
  max ((R / (R-r)) * ‖wOuter‖) ((r / (R-r)) * ‖wInner‖)

omit [CompleteSpace A] in
theorem crossSystem_norm_le (hr : 0 ≤ r) (h : r < R)
    (wInner : Trace A r) (wOuter : Trace A R) :
    ‖crossSystem hr h wInner wOuter‖ ≤ crossSystemBound wInner wOuter := by
  have hcr : 0 ≤ r/(R-r) := div_nonneg hr (sub_nonneg.mpr h.le)
  have hcR : 0 ≤ R/(R-r) := div_nonneg (hr.trans h.le) (sub_nonneg.mpr h.le)
  apply ContinuousLinearMap.opNorm_le_bound _
    (le_trans (mul_nonneg hcR (norm_nonneg _)) (le_max_left _ _))
  intro v
  rw [crossSystem_apply, Prod.norm_def, max_le_iff]
  constructor
  · calc
      _ ≤ (R / |R-r|) * ‖v.2 * wOuter‖ := crossLinear_norm_le (hr.trans h.le) h.ne' (v.2 * wOuter)
      _ ≤ (R / (R-r)) * (‖v‖ * ‖wOuter‖) := by
        rw [abs_of_pos (sub_pos.mpr h)]
        exact mul_le_mul_of_nonneg_left
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (by rw [Prod.norm_def]; exact le_max_right _ _) (norm_nonneg _))) hcR
      _ = ((R / (R-r)) * ‖wOuter‖) * ‖v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · calc
      _ ≤ (r / |r-R|) * ‖v.1 * wInner‖ := crossLinear_norm_le hr h.ne (v.1 * wInner)
      _ ≤ (r / (R-r)) * (‖v‖ * ‖wInner‖) := by
        rw [abs_of_neg (sub_neg.mpr h), neg_sub]
        exact mul_le_mul_of_nonneg_left
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (by rw [Prod.norm_def]; exact le_max_left _ _) (norm_nonneg _))) hcr
      _ = ((r / (R-r)) * ‖wInner‖) * ‖v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- The actual trace pair satisfying the two cross-contour equations is
the Neumann solution and has controlled norm. -/
theorem tracePair_norm_le (hr : 0 ≤ r) (h : r < R)
    (wInner : Trace A r) (wOuter : Trace A R)
    (hb : crossSystemBound wInner wOuter ≤ 1/2)
    (b v : TracePair A r R) (hv : v = b + crossSystem hr h wInner wOuter v) :
    ‖v‖ ≤ 2 * ‖b‖ := by
  let T := crossSystem hr h wInner wOuter
  have hT : ‖T‖ ≤ 1/2 := (crossSystem_norm_le hr h _ _).trans hb
  have hlt : ‖T‖ < 1 := by linarith
  rw [solution_unique T hlt b v hv]
  refine (solution_norm_le T hlt b).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [inv_eq_one_div]
  exact (div_le_iff₀ (by linarith : 0 < 1-‖T‖)).2 (by linarith)

end InhomogeneousModels.BridgeRHP.Cauchy
