module

public import InhomogeneousModels.BridgeRHPCauchyNeumann

/-! Exact Cauchy step for the two small triangular jumps in Proposition 13.16.
The projections below select the block column unchanged on the respective
circle. All equations refer to the actual one-sided extensions. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Topology
namespace InhomogeneousModels.BridgeRHP.Cauchy

open SmallNorm

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable {r R : ℝ}

/-- Opposing triangular jump deviations, in algebraic form. Both circles are
counterclockwise. The source's inner clockwise convention is equivalent to
changing the sign of its nilpotent deviation. -/
structure AlternatingJumps {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {r R : ℝ} (F : Sections A r R) where
  eInner : A
  eOuter : A
  wInner : Trace A r
  wOuter : Trace A R
  inner_jump : ∀ z : Circle r, F.inner z = F.middle z * (1 + wInner z)
  outer_jump : ∀ z : Circle R, F.middle z = F.outer z * (1 + wOuter z)
  inner_left : ∀ z : Circle r, eInner * wInner z = wInner z
  inner_right_same : ∀ z : Circle r, wInner z * eInner = 0
  inner_right_other : ∀ z : Circle r, wInner z * eOuter = wInner z
  outer_left : ∀ z : Circle R, eOuter * wOuter z = wOuter z
  outer_right_same : ∀ z : Circle R, wOuter z * eOuter = 0
  outer_right_other : ∀ z : Circle R, wOuter z * eInner = wOuter z

namespace AlternatingJumps

variable {F : Sections A r R} (d : AlternatingJumps F)

/-- Only the untouched column trace on each circle is an unknown. -/
def columnTraces : TracePair A r R :=
  (toTrace (fun z => F.inner z * d.eInner)
    ((F.continuous_inner.mono sphere_subset_closedBall).mul continuousOn_const),
   toTrace (fun z => F.outer z * d.eOuter)
    ((F.continuous_outer.mono outerCircle_subset_closedExterior).mul continuousOn_const))

def seed : TracePair A r R :=
  (ContinuousMap.const _ (F.atInfinity * d.eInner),
   ContinuousMap.const _ (F.atInfinity * d.eOuter))

omit [CompleteSpace A] in
theorem seed_norm_le :
    ‖d.seed‖ ≤ max ‖F.atInfinity * d.eInner‖ ‖F.atInfinity * d.eOuter‖ := by
  rw [Prod.norm_def]
  apply max_le
  · exact ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun _ => le_rfl)).trans (le_max_left _ _)
  · exact ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun _ => le_rfl)).trans (le_max_right _ _)

omit [CompleteSpace A] in
theorem innerColumn_glues (z : Circle r) :
    F.inner z * d.eInner = F.middle z * d.eInner := by
  rw [d.inner_jump z, mul_add, mul_one, add_mul, mul_assoc (F.middle z), d.inner_right_same,
    mul_zero, add_zero]

omit [CompleteSpace A] in
theorem jumpInner_eq (h : r ≤ R) :
    F.jumpInner h = d.columnTraces.1 * d.wInner := by
  apply ContinuousMap.ext
  intro z
  change F.inner z - F.middle z = (F.inner z * d.eInner) * d.wInner z
  rw [d.innerColumn_glues z, mul_assoc, d.inner_left, d.inner_jump z, mul_add, mul_one, add_sub_cancel_left]

omit [CompleteSpace A] in
theorem jumpOuter_eq (h : r ≤ R) :
    F.jumpOuter h = d.columnTraces.2 * d.wOuter := by
  apply ContinuousMap.ext
  intro z
  change F.middle z - F.outer z = (F.outer z * d.eOuter) * d.wOuter z
  rw [mul_assoc, d.outer_left, d.outer_jump z, mul_add, mul_one, add_sub_cancel_left]

/-- The exact two-circle Cauchy equations for the projected trace pair. -/
theorem actual_crossSystem (hr : 0 < r) (h : r < R) :
    d.columnTraces = d.seed + crossSystem hr.le h d.wInner d.wOuter d.columnTraces := by
  rw [crossSystem_apply]
  apply Prod.ext
  · apply ContinuousMap.ext
    intro z
    let G := F.map (rightMultiply d.eInner)
    have hzero : G.jumpInner h.le = 0 := by
      apply ContinuousMap.ext
      intro w
      change F.inner w * d.eInner - F.middle w * d.eInner = 0
      rw [d.innerColumn_glues w, sub_self]
    have hother : G.jumpOuter h.le = d.columnTraces.2 * d.wOuter := by
      apply ContinuousMap.ext
      intro w
      change F.middle w * d.eInner - F.outer w * d.eInner =
        (F.outer w * d.eOuter) * d.wOuter w
      have eq := congrArg (fun T : Trace A R => T w) (d.jumpOuter_eq h.le)
      change F.middle w - F.outer w = (F.outer w * d.eOuter) * d.wOuter w at eq
      rw [← sub_mul, eq, mul_assoc ((F.outer w) * d.eOuter), d.outer_right_other]
    have eq := G.inner_cross_equation hr h hzero z
    rw [hother] at eq
    exact eq
  · apply ContinuousMap.ext
    intro z
    let G := F.map (rightMultiply d.eOuter)
    have hzero : G.jumpOuter h.le = 0 := by
      apply ContinuousMap.ext
      intro w
      change F.middle w * d.eOuter - F.outer w * d.eOuter = 0
      rw [d.outer_jump w, mul_add, mul_one, add_mul, mul_assoc (F.outer w),
        d.outer_right_same, mul_zero, add_zero, sub_self]
    have hother : G.jumpInner h.le = d.columnTraces.1 * d.wInner := by
      apply ContinuousMap.ext
      intro w
      change F.inner w * d.eOuter - F.middle w * d.eOuter =
        (F.inner w * d.eInner) * d.wInner w
      have eq := congrArg (fun T : Trace A r => T w) (d.jumpInner_eq h.le)
      change F.inner w - F.middle w = (F.inner w * d.eInner) * d.wInner w at eq
      rw [← sub_mul, eq, mul_assoc ((F.inner w) * d.eInner), d.inner_right_other]
    have eq := G.outer_cross_equation hr h hzero z
    rw [hother] at eq
    exact eq

/-- Uniform off-contour bound via explicit lower bounds on the two distances.
This formulation applies to every fixed compact set away from the circles. -/
theorem eval_sub_norm_le_of_distances (hr : 0 < r) (h : r < R)
    (hb : crossSystemBound d.wInner d.wOuter ≤ 1/2)
    {z : ℂ} {δr δR : ℝ} (hdr : 0 < δr) (hdR : 0 < δR)
    (hInner : ∀ s ∈ Circle r, δr ≤ ‖s-z‖)
    (hOuter : ∀ s ∈ Circle R, δR ≤ ‖s-z‖) :
    ‖F.eval z - F.atInfinity‖ ≤ 2 * ‖d.seed‖ *
      ((r / δr) * ‖d.wInner‖ + (R / δR) * ‖d.wOuter‖) := by
  have hR := hr.trans h
  have hzr : ‖z‖ ≠ r := not_mem_circle_iff.mp (fun hz => hdr.not_ge (by simpa only [sub_self, norm_zero] using hInner z hz))
  have hzR : ‖z‖ ≠ R := not_mem_circle_iff.mp (fun hz => hdR.not_ge (by simpa only [sub_self, norm_zero] using hOuter z hz))
  have hcol := tracePair_norm_le hr.le h d.wInner d.wOuter hb d.seed d.columnTraces
    (d.actual_crossSystem hr h)
  rw [F.eval_sub_eq_cauchy hr h hzr hzR, d.jumpInner_eq h.le, d.jumpOuter_eq h.le]
  have hi := transform_norm_le_of_distance hr.le hdr
    (fun s hs => (show ‖traceExtension (d.columnTraces.1 * d.wInner) s‖ ≤
      ‖d.columnTraces.1 * d.wInner‖ by
      rw [traceExtension, dite_eq_left hs]
      exact ContinuousMap.norm_coe_le_norm (d.columnTraces.1 * d.wInner) (⟨s, hs⟩ : Circle r))) hInner
  have ho := transform_norm_le_of_distance hR.le hdR
    (fun s hs => (show ‖traceExtension (d.columnTraces.2 * d.wOuter) s‖ ≤
      ‖d.columnTraces.2 * d.wOuter‖ by
      rw [traceExtension, dite_eq_left hs]
      exact ContinuousMap.norm_coe_le_norm (d.columnTraces.2 * d.wOuter) (⟨s, hs⟩ : Circle R))) hOuter
  have h1 : ‖d.columnTraces.1‖ ≤ 2 * ‖d.seed‖ :=
    (show ‖d.columnTraces.1‖ ≤ ‖d.columnTraces‖ by rw [Prod.norm_def]; exact le_max_left _ _).trans hcol
  have h2 : ‖d.columnTraces.2‖ ≤ 2 * ‖d.seed‖ :=
    (show ‖d.columnTraces.2‖ ≤ ‖d.columnTraces‖ by rw [Prod.norm_def]; exact le_max_right _ _).trans hcol
  calc
    _ ≤ (r / δr) * ‖d.columnTraces.1 * d.wInner‖ +
        (R / δR) * ‖d.columnTraces.2 * d.wOuter‖ := (norm_add_le _ _).trans (add_le_add hi ho)
    _ ≤ (r / δr) * ((2 * ‖d.seed‖) * ‖d.wInner‖) +
        (R / δR) * ((2 * ‖d.seed‖) * ‖d.wOuter‖) :=
      add_le_add
        (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))) (div_nonneg hr.le hdr.le))
        (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) (div_nonneg hR.le hdR.le))
    _ = _ := by ring

/-- Pointwise estimate with the exact radial gaps in the denominators. -/
theorem eval_sub_norm_le (hr : 0 < r) (h : r < R)
    (hb : crossSystemBound d.wInner d.wOuter ≤ 1/2)
    {z : ℂ} (hzr : ‖z‖ ≠ r) (hzR : ‖z‖ ≠ R) :
    ‖F.eval z - F.atInfinity‖ ≤ 2 * ‖d.seed‖ *
      ((r / |r - ‖z‖|) * ‖d.wInner‖ + (R / |R - ‖z‖|) * ‖d.wOuter‖) :=
  d.eval_sub_norm_le_of_distances hr h hb
    (abs_pos.mpr (sub_ne_zero.mpr hzr.symm)) (abs_pos.mpr (sub_ne_zero.mpr hzR.symm))
    (fun _ hs => norm_radius_gap_le hs z) (fun _ hs => norm_radius_gap_le hs z)

end AlternatingJumps
end InhomogeneousModels.BridgeRHP.Cauchy
