module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Topology.ContinuousMap.Compact

/-! Normalized Cauchy transforms of continuous traces on a complex circle.
The cross-circle operator is bounded in the supremum norm by the inverse
distance between the two circles. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Complex Set Metric Filter
open scoped Topology
namespace InhomogeneousModels.BridgeRHP.Cauchy

variable {E : Type*} [NormedAddCommGroup E]

/-- The positively oriented circle `|z|=r`. -/
abbrev Circle (r : ℝ) := sphere (0 : ℂ) r

instance circleCompactSpace (r : ℝ) : CompactSpace (Circle r) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere 0 r)

/-- Continuous traces on the actual circle, with its supremum norm. -/
abbrev Trace (E : Type*) [TopologicalSpace E] (r : ℝ) := C(Circle r, E)

/-- The values of this extension away from the circle do not enter the integral. -/
def traceExtension {r : ℝ} (f : Trace E r) (s : ℂ) : E :=
  if hs : s ∈ Circle r then f ⟨s, hs⟩ else 0

@[simp] theorem traceExtension_apply {r : ℝ} (f : Trace E r) (s : Circle r) :
    traceExtension f (s : ℂ) = f s := by rw [traceExtension, dite_eq_left s.property]

theorem traceExtension_continuousOn {r : ℝ} (f : Trace E r) :
    ContinuousOn (traceExtension f) (Circle r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (Circle r).domRestrict (traceExtension f) = f := by
    funext s
    exact traceExtension_apply f s
  rw [he]
  exact f.continuous

variable [NormedSpace ℂ E]

/-- Standard counterclockwise Cauchy integral divided by `2π i`. -/
def transform (r : ℝ) (f : ℂ → E) (z : ℂ) : E :=
  (2 * Real.pi * I : ℂ)⁻¹ • ∮ s in C(0, r), (s - z)⁻¹ • f s

theorem transform_congr {r : ℝ} (hr : 0 ≤ r) {f g : ℂ → E}
    (h : EqOn f g (Circle r)) (z : ℂ) :
    transform r f z = transform r g z := by
  unfold transform
  rw [circleIntegral.integral_congr hr (fun s hs => by rw [h hs])]

theorem transform_differentiableAt {r : ℝ} (hr : 0 ≤ r) {f : ℂ → E}
    (hf : ContinuousOn f (Circle r)) {z : ℂ} (hz : z ∉ Circle r) :
    DifferentiableAt ℂ (transform r f) z := by
  have hd := hasDerivAt_circleIntegral_sub_inv_smul (hf.circleIntegrable hr)
    (by simpa only [abs_of_nonneg hr] using hz)
  exact (hd.const_smul (2 * Real.pi * I : ℂ)⁻¹).differentiableAt

theorem transform_add {r : ℝ} (hr : 0 ≤ r) {f g : ℂ → E}
    (hf : ContinuousOn f (Circle r)) (hg : ContinuousOn g (Circle r))
    {z : ℂ} (hz : z ∉ Circle r) :
    transform r (fun s => f s + g s) z = transform r f z + transform r g z := by
  have hh : z ∉ sphere (0 : ℂ) |r| := by simpa only [abs_of_nonneg hr] using hz
  simp only [transform, smul_add,
    circleIntegral.integral_add (show CircleIntegrable (fun s => (s - z)⁻¹ • f s) 0 r from by
      simpa only [zpow_neg_one] using (hf.circleIntegrable hr).sub_zpow_smul (-1) hh)
      (show CircleIntegrable (fun s => (s - z)⁻¹ • g s) 0 r from by
      simpa only [zpow_neg_one] using (hg.circleIntegrable hr).sub_zpow_smul (-1) hh)]

theorem transform_smul (r : ℝ) (c : ℂ) (f : ℂ → E) (z : ℂ) :
    transform r (fun s => c • f s) z = c • transform r f z := by
  unfold transform
  simp_rw [smul_comm (_⁻¹ : ℂ) c (f _), circleIntegral.integral_smul]
  exact smul_comm _ _ _

/-- Pointwise bound using separation from the contour by any positive distance. -/
theorem transform_norm_le_of_distance {r d M : ℝ} (hr : 0 ≤ r) (hd : 0 < d)
    {f : ℂ → E} (hf : ∀ s ∈ Circle r, ‖f s‖ ≤ M)
    {z : ℂ} (hz : ∀ s ∈ Circle r, d ≤ ‖s - z‖) :
    ‖transform r f z‖ ≤ (r / d) * M := by
  calc
    ‖transform r f z‖ ≤ r * (d⁻¹ * M) := by
      refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
        (f := fun s => (s - z)⁻¹ • f s) hr (fun s hs => ?_)
      rw [norm_smul, norm_inv]
      exact mul_le_mul (inv_anti₀ hd (hz s hs)) (hf s hs) (norm_nonneg _) (by positivity)
    _ = (r / d) * M := by ring

theorem norm_radius_gap_le {r : ℝ} {s : ℂ} (hs : s ∈ Circle r) (z : ℂ) :
    |r - ‖z‖| ≤ ‖s - z‖ := by
  have he : ‖s‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hs
  rw [← he]
  exact abs_norm_sub_norm_le _ _

/-- The Cauchy transform as a bounded operator from one circle to a distinct
concentric circle. The same-circle singular operator is never used. -/
def crossLinear {r R : ℝ} (hr : 0 ≤ r) (h : r ≠ R) :
    Trace E r →ₗ[ℂ] Trace E R where
  toFun f :=
    ⟨fun z => transform r (traceExtension f) z,
      continuous_iff_continuousAt.2 (fun z =>
        (transform_differentiableAt hr (traceExtension_continuousOn f) (z := z)
          (fun hz => h ((mem_sphere.mp hz).symm.trans (mem_sphere.mp z.property)))).continuousAt.comp
           continuous_subtype_val.continuousAt)⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro z
    have hz : (z : ℂ) ∉ Circle r :=
      fun hz => h ((mem_sphere.mp hz).symm.trans (mem_sphere.mp z.property))
    change transform r (traceExtension (f + g)) z =
      transform r (traceExtension f) z + transform r (traceExtension g) z
    rw [← transform_add hr (traceExtension_continuousOn f) (traceExtension_continuousOn g) hz]
    exact transform_congr hr (fun s hs => by
      simp only [traceExtension, dite_eq_left hs]
      rfl) z
  map_smul' c f := by
    apply ContinuousMap.ext
    intro z
    change transform r (traceExtension (c • f)) z = c • transform r (traceExtension f) z
    rw [← transform_smul]
    exact transform_congr hr (fun s hs => by
      simp only [traceExtension, dite_eq_left hs]
      rfl) z

theorem crossLinear_norm_le {r R : ℝ} (hr : 0 ≤ r) (h : r ≠ R) (f : Trace E r) :
    ‖crossLinear hr h f‖ ≤ (r / |r - R|) * ‖f‖ := by
  have hd : 0 < |r - R| := abs_pos.mpr (sub_ne_zero.mpr h)
  refine (ContinuousMap.norm_le _ (mul_nonneg (div_nonneg hr hd.le) (norm_nonneg _))).mpr ?_
  intro z
  change ‖transform r (traceExtension f) z‖ ≤ _
  refine transform_norm_le_of_distance hr hd (fun s hs => ?_) (fun s hs => ?_)
  · rw [show traceExtension f s = f ⟨s, hs⟩ by rw [traceExtension, dite_eq_left hs]]
    exact f.norm_coe_le_norm ⟨s, hs⟩
  · have hz : ‖(z : ℂ)‖ = R := by simp
    simpa only [hz] using norm_radius_gap_le hs (z : ℂ)

def cross {r R : ℝ} (hr : 0 ≤ r) (h : r ≠ R) : Trace E r →L[ℂ] Trace E R :=
  (crossLinear hr h).mkContinuous (r / |r - R|) (crossLinear_norm_le hr h)

theorem cross_apply {r R : ℝ} (hr : 0 ≤ r) (h : r ≠ R) (f : Trace E r) (z : Circle R) :
    cross hr h f z = transform r (traceExtension f) z := rfl

theorem cross_norm_le {r R : ℝ} (hr : 0 ≤ r) (h : r ≠ R) :
    ‖cross hr h (E := E)‖ ≤ r / |r - R| :=
  ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hr (abs_nonneg _)) (crossLinear_norm_le hr h)

end InhomogeneousModels.BridgeRHP.Cauchy
