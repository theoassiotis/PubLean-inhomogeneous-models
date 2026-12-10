module

public import InhomogeneousModels.BesselKernelLimitFactors

/-! The concrete Section 14 fixed-circle double-integral limit (148).
The original-kernel contour-change adapter is deliberately separate. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter Set
namespace InhomogeneousModels
namespace BesselKernelLimit
open BesselRateLimit

/-- The fixed source contours |z|=1 and |v|=2. -/
def zContour : Contour := circleContour 0 1 (by norm_num)
def vContour : Contour := circleContour 0 2 (by norm_num)
def kernelTrace : Set (ℂ × ℂ) := Metric.sphere (0 : ℂ) 1 ×ˢ Metric.sphere (0 : ℂ) 2

theorem kernelTrace_compact : IsCompact kernelTrace :=
  (isCompact_sphere (0 : ℂ) 1).prod (isCompact_sphere (0 : ℂ) 2)

theorem kernelTrace_norms {zv : ℂ × ℂ} (h : zv ∈ kernelTrace) : ‖zv.1‖ = 1 ∧ ‖zv.2‖ = 2 := by
  simpa only [kernelTrace, Set.mem_prod, Metric.mem_sphere, dist_zero_right] using h

theorem kernelTrace_ne_zero {zv : ℂ × ℂ} (h : zv ∈ kernelTrace) :
    zv.1 ≠ 0 ∧ zv.2 ≠ 0 ∧ zv.2 - zv.1 ≠ 0 := by
  obtain ⟨hz, hv⟩ := kernelTrace_norms h
  refine ⟨?_, ?_, ?_⟩
  · intro he; simp [he] at hz
  · intro he; simp [he] at hv
  · intro he
    have hh := congrArg norm (sub_eq_zero.mp he)
    linarith

theorem kernelTrace_subset : kernelTrace ⊆
    Metric.closedBall (0 : ℂ) 2 ×ˢ Metric.closedBall (0 : ℂ) 2 := by
  intro zv h
  obtain ⟨hz, hv⟩ := kernelTrace_norms h
  simpa only [Set.mem_prod, Metric.mem_closedBall, dist_zero_right, hz, hv] using
    (show (1 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2 by norm_num)

/-- The fixed factors `z^x/v^(y+1) exp(z⁻¹-v⁻¹)/(v-z)` in (148). -/
def fixedFactor (x y : ℤ) (zv : ℂ × ℂ) : ℂ :=
  zv.1 ^ x / zv.2 ^ (y + 1) * Complex.exp (zv.1⁻¹ - zv.2⁻¹) / (zv.2 - zv.1)

/-- The gauged pre-limit density after the exact product decomposition (146). -/
def prelimitDensity (a : Rates) (ζ : ℝ) (N : ℕ) (x y : ℤ) (zv : ℂ × ℂ) : ℂ :=
  fixedFactor x y zv * (prefixRatio a ζ N x y zv * binomialRatio ζ N zv)

/-- Literal limiting density in (148), retaining the source signs and order. -/
def limitingDensity (ζ ā : ℝ) (x y : ℤ) (zv : ℂ × ℂ) : ℂ :=
  zv.1 ^ x / zv.2 ^ (y + 1) *
    Complex.exp (zv.1⁻¹ - zv.2⁻¹ + (zv.2 - zv.1) * ((ζ * ā : ℝ) : ℂ)) / (zv.2 - zv.1)

theorem limitingDensity_eq (ζ ā : ℝ) (x y : ℤ) :
    limitingDensity ζ ā x y = fun zv => fixedFactor x y zv *
      Complex.exp ((zv.2 - zv.1) * ((ζ * ā : ℝ) : ℂ)) := by
  funext zv
  unfold limitingDensity fixedFactor
  rw [Complex.exp_add]
  ring

theorem continuousOn_fixedFactor (x y : ℤ) : ContinuousOn (fixedFactor x y) kernelTrace := by
  have hz : ∀ zv ∈ kernelTrace, zv.1 ≠ 0 := fun _ h => (kernelTrace_ne_zero h).1
  have hv : ∀ zv ∈ kernelTrace, zv.2 ≠ 0 := fun _ h => (kernelTrace_ne_zero h).2.1
  have hd : ∀ zv ∈ kernelTrace, zv.2 - zv.1 ≠ 0 := fun _ h => (kernelTrace_ne_zero h).2.2
  have hpz := continuous_fst.continuousOn.zpow₀ x (fun zv h => Or.inl (hz zv h))
  have hpv := continuous_snd.continuousOn.zpow₀ (y + 1) (fun zv h => Or.inl (hv zv h))
  exact ((hpz.div hpv (fun zv h => zpow_ne_zero _ (hv zv h))).mul
    (Complex.continuous_exp.comp_continuousOn
      ((continuous_fst.continuousOn.inv₀ hz).sub (continuous_snd.continuousOn.inv₀ hv)))).div
    (continuous_snd.continuousOn.sub continuous_fst.continuousOn) hd

theorem continuousOn_limitingDensity (ζ ā : ℝ) (x y : ℤ) :
    ContinuousOn (limitingDensity ζ ā x y) kernelTrace := by
  rw [limitingDensity_eq]
  exact (continuousOn_fixedFactor x y).mul (by fun_prop)

/-- Uniform convergence of the entire concrete pre-limit integrand, for
every fixed pair of integer centered positions. -/
theorem prelimitDensity_tendstoUniformlyOn (a : Rates) (ζ ā : ℝ)
    (hmean : Tendsto (rateMean a) atTop (𝓝 ā)) (x y : ℤ) :
    TendstoUniformlyOn (fun N => prelimitDensity a ζ N x y) (limitingDensity ζ ā x y)
      atTop kernelTrace := by
  have hb := (bulk_tendstoUniformlyOn a ζ ā hmean x y 2 (by norm_num)).mono kernelTrace_subset
  have h := uniform_mul_compact kernelTrace_compact (uniform_const (fixedFactor x y) kernelTrace)
    hb (continuousOn_fixedFactor x y) (by fun_prop)
  rw [limitingDensity_eq]
  exact h

theorem prelimitDensity_continuous_eventually (a : Rates) (ζ : ℝ) (x y : ℤ) :
    ∀ᶠ N : ℕ in atTop, ContinuousOn (prelimitDensity a ζ N x y) kernelTrace := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * (2 * coefficientBound a ζ)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * (2 * (|ζ| * 3)))] with N hN ha hb
  exact (continuousOn_fixedFactor x y).mul
    (((continuousOn_prefixRatio a ζ x y hN (by norm_num) ha).mono kernelTrace_subset).mul
      ((continuousOn_binomialRatio ζ hN (by norm_num) hb).mono kernelTrace_subset))

/-- The normalized pre-limit double integral; the remaining original-kernel
bridge is the explicitly separate contour-change obligation. -/
def rescaledIntegral (a : Rates) (ζ : ℝ) (N : ℕ) (x y : ℤ) : ℂ :=
  doubleContourIntegral zContour vContour (prelimitDensity a ζ N x y)

/-- The literal double contour integral on the right of (148). -/
def limitingIntegral (ζ ā : ℝ) (x y : ℤ) : ℂ :=
  doubleContourIntegral zContour vContour (limitingDensity ζ ā x y)

/-- The concrete (146)--(148) limit, after removing the explicit conjugating
rate/power prefactors. This theorem assumes exactly bounded rates and an
existing Cesàro average; positivity of ζ is only needed by the original
physical time/contour-change interpretation. -/
theorem rescaledIntegral_tendsto (a : Rates) (ζ ā : ℝ)
    (hmean : Tendsto (rateMean a) atTop (𝓝 ā)) (x y : ℤ) :
    Tendsto (fun N => rescaledIntegral a ζ N x y) atTop (𝓝 (limitingIntegral ζ ā x y)) := by
  apply doubleContourIntegral_tendsto zContour vContour
  · simpa only [zContour, vContour, circleContour_trace, kernelTrace] using
      prelimitDensity_tendstoUniformlyOn a ζ ā hmean x y
  · simpa only [zContour, vContour, circleContour_trace, kernelTrace] using
      prelimitDensity_continuous_eventually a ζ x y
  · simpa only [zContour, vContour, circleContour_trace, kernelTrace] using
      continuousOn_limitingDensity ζ ā x y

end BesselKernelLimit
end InhomogeneousModels
