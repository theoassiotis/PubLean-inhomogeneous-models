module

public import InhomogeneousModels.BridgeCircleDeformation

/-! The last deformation in Theorem 13.7, from the two circles used for
the asymptotic estimates to circles close to the unit circle. The Cauchy
pole stays strictly between the integration variables throughout. -/
@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric

namespace InhomogeneousModels.BridgeCircle

open BesselKernelLimit (doubleContourIntegral)

/-- A separated Cauchy density. The outer variable `w` is first. -/
def cauchyDensity (A B : ℂ → ℂ) (wz : ℂ × ℂ) : ℂ :=
  A wz.1 * B wz.2 / (wz.2-wz.1)

private theorem ne_of_norm_lt {x y : ℂ} (h : ‖x‖<‖y‖) : x ≠ y :=
  fun he => h.ne (congrArg norm he)

private theorem cauchyDensity_continuousOn {T t : ℝ} (htT : t<T) {A B : ℂ → ℂ}
    (hA : ContinuousOn A (sphere 0 T)) (hB : ContinuousOn B (sphere 0 t)) :
    ContinuousOn (cauchyDensity A B) (sphere 0 T ×ˢ sphere 0 t) := by
  have hden (wz : ℂ × ℂ) (hx : wz ∈ sphere (0 : ℂ) T ×ˢ sphere (0 : ℂ) t) : wz.2-wz.1 ≠ 0 := by
    have hw : ‖wz.1‖=T := by simpa [mem_sphere, dist_zero_right] using hx.1
    have hz : ‖wz.2‖=t := by simpa [mem_sphere, dist_zero_right] using hx.2
    exact sub_ne_zero.mpr (ne_of_norm_lt (by simpa only [hw,hz] using htT))
  exact ((hA.comp continuous_fst.continuousOn (fun _ hx => hx.1)).mul
    (hB.comp continuous_snd.continuousOn (fun _ hx => hx.2))).div
      (continuous_snd.sub continuous_fst).continuousOn hden

/-- Both final radii may approach one, provided the two annuli are pole-free
for the scalar factors and the final circles remain disjoint. -/
theorem doubleContourIntegral_cauchy_deform {r s S R : ℝ}
    (hr : 0<r) (hrs : r≤s) (hsS : s<S) (hSR : S≤R) {A B : ℂ → ℂ}
    (hA : ∀ w : ℂ, S≤‖w‖ → ‖w‖≤R → DifferentiableAt ℂ A w)
    (hB : ∀ z : ℂ, r≤‖z‖ → ‖z‖≤s → DifferentiableAt ℂ B z) :
    doubleContourIntegral (circleContour 0 R (hr.trans_le (hrs.trans (hsS.le.trans hSR))))
      (circleContour 0 r hr) (cauchyDensity A B) =
      doubleContourIntegral (circleContour 0 S ((hr.trans_le hrs).trans hsS))
        (circleContour 0 s (hr.trans_le hrs)) (cauchyDensity A B) := by
  have hs := hr.trans_le hrs
  have hS := hs.trans hsS
  have hR := hS.trans_le hSR
  have hAS : ContinuousOn A (sphere 0 S) := by
    intro w hw
    have h : ‖w‖=S := by simpa [mem_sphere, dist_zero_right] using hw
    exact (hA w h.ge (h ▸ hSR)).continuousAt.continuousWithinAt
  have hAR : ContinuousOn A (sphere 0 R) := by
    intro w hw
    have h : ‖w‖=R := by simpa [mem_sphere, dist_zero_right] using hw
    exact (hA w (h ▸ hSR) h.le).continuousAt.continuousWithinAt
  have hBs : ContinuousOn B (sphere 0 s) := by
    intro z hz
    have h : ‖z‖=s := by simpa [mem_sphere, dist_zero_right] using hz
    exact (hB z (h ▸ hrs) h.le).continuousAt.continuousWithinAt
  have hi (w : ℂ) (hw : w ∈ sphere (0 : ℂ) R) (z : ℂ) (hzr : r≤‖z‖) (hzs : ‖z‖≤s) :
      DifferentiableAt ℂ (fun x => cauchyDensity A B (w,x)) z := by
    have h : ‖w‖=R := by simpa [mem_sphere, dist_zero_right] using hw
    have hne : z-w ≠ 0 :=
      sub_ne_zero.mpr (ne_of_norm_lt (hzs.trans_lt (hsS.trans_le hSR) |>.trans_le h.ge))
    exact ((differentiableAt_const (A w)).mul (hB z hzr hzs)).fun_div
      (differentiableAt_id.sub_const w) hne
  have ho (z : ℂ) (hz : z ∈ sphere (0 : ℂ) s) (w : ℂ) (hws : S≤‖w‖) (hwr : ‖w‖≤R) :
      DifferentiableAt ℂ (fun x => cauchyDensity A B (x,z)) w := by
    have h : ‖z‖=s := by simpa [mem_sphere, dist_zero_right] using hz
    have hne : z-w ≠ 0 := sub_ne_zero.mpr (ne_of_norm_lt (h.le.trans_lt (hsS.trans_le hws)))
    exact ((hA w hws hwr).mul (differentiableAt_const (B z))).fun_div
      ((differentiableAt_const z).sub differentiableAt_id) hne
  exact (doubleContourIntegral_inner_deform hR hr hrs hi).symm.trans
    (doubleContourIntegral_outer_deform hS hSR hs
      (cauchyDensity_continuousOn hsS hAS hBs)
      (cauchyDensity_continuousOn (hsS.trans_le hSR) hAR hBs) ho).symm

/-- The source intermediate evaluation radii fit strictly between the two
jump circles and their common analytic window. -/
theorem exists_source_evaluation_radii {c η : ℝ}
    (hc : 0≤c) (hc3 : c<1/3) (hη : 0<η) (hηc : η<1-2*c) :
    ∃ ρ r R : ℝ, max c η < r ∧ r < ρ ∧ ρ < 1-2*c ∧
      1 < ρ⁻¹ ∧ ρ⁻¹ < R ∧ R < η⁻¹ := by
  have hmax : max c η < 1-2*c := max_lt_iff.mpr ⟨by linarith,hηc⟩
  let ρ := (max c η + (1-2*c))/2
  have hρl : max c η < ρ := by dsimp [ρ]; linarith
  have hρh : ρ < 1-2*c := by dsimp [ρ]; linarith
  have hρ0 : 0<ρ := hη.trans (lt_of_le_of_lt (le_max_right c η) hρl)
  have hρ1 : ρ<1 := by linarith
  have hρi : 1<ρ⁻¹ := by
    rw [inv_eq_one_div]
    exact (lt_div_iff₀ hρ0).mpr (by simpa only [one_mul] using hρ1)
  have hηi : ρ⁻¹<η⁻¹ := (inv_lt_inv₀ hρ0 hη).mpr (lt_of_le_of_lt (le_max_right c η) hρl)
  refine ⟨ρ, (max c η+ρ)/2, (ρ⁻¹+η⁻¹)/2, by linarith, by linarith, hρh, hρi,
    by linarith, by linarith⟩

/-- Every choice of one inner and one outer radius gives the same source
integral within the common pole-free windows on each side of the unit circle. -/
theorem doubleContourIntegral_cauchy_eq_on_unit_windows {r₀ R₀ r R s S : ℝ}
    (hr₀ : 0<r₀) (hr : r₀≤r) (hr1 : r<1) (h1R : 1<R) (hR : R≤R₀)
    (hs : r₀≤s) (hs1 : s<1) (h1S : 1<S) (hS : S≤R₀) {A B : ℂ → ℂ}
    (hA : ∀ w : ℂ, 1≤‖w‖ → ‖w‖≤R₀ → DifferentiableAt ℂ A w)
    (hB : ∀ z : ℂ, r₀≤‖z‖ → ‖z‖≤1 → DifferentiableAt ℂ B z) :
    doubleContourIntegral (circleContour 0 R (zero_lt_one.trans h1R))
      (circleContour 0 r (hr₀.trans_le hr)) (cauchyDensity A B) =
      doubleContourIntegral (circleContour 0 S (zero_lt_one.trans h1S))
        (circleContour 0 s (hr₀.trans_le hs)) (cauchyDensity A B) := by
  have hfirst := doubleContourIntegral_cauchy_deform hr₀ hr (hr1.trans h1R) hR
    (fun w hw hwr => hA w (h1R.le.trans hw) hwr)
    (fun z hz hzr => hB z hz (hzr.trans hr1.le))
  have hsecond := doubleContourIntegral_cauchy_deform hr₀ hs (hs1.trans h1S) hS
    (fun w hw hws => hA w (h1S.le.trans hw) hws)
    (fun z hz hzs => hB z hz (hzs.trans hs1.le))
  exact hfirst.symm.trans hsecond

/-- Fixing a pole-free window still permits radii arbitrarily close to one
from below and above. -/
theorem exists_near_unit_radii {r R ε : ℝ} (hr : r<1) (hR : 1<R) (hε : 0<ε) :
    ∃ s S : ℝ, r ≤ s ∧ 1-ε < s ∧ s < 1 ∧ 1 < S ∧ S < 1+ε ∧ S ≤ R := by
  have hs : max r (1-ε) < 1 := max_lt_iff.mpr ⟨hr,by linarith⟩
  have hS : 1 < min R (1+ε) := lt_min_iff.mpr ⟨hR,by linarith⟩
  refine ⟨(max r (1-ε)+1)/2, (min R (1+ε)+1)/2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [le_max_left r (1-ε)]
  · linarith [le_max_right r (1-ε)]
  · linarith
  · linarith
  · linarith [min_le_right R (1+ε)]
  · linarith [min_le_left R (1+ε)]

end InhomogeneousModels.BridgeCircle
