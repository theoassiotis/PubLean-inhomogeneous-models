module

public import InhomogeneousModels.BridgeRHPCauchyCircle

/-! Cauchy representation for a normalized function holomorphic off two
concentric circles, allowing one-sided continuous extensions at the cuts.
The contours are both counterclockwise, so each jump is the inner value
minus the outer value. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Complex Set Metric Filter
open scoped Topology
namespace InhomogeneousModels.BridgeRHP.Cauchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem not_mem_circle_iff {r : ℝ} {z : ℂ} : z ∉ Circle r ↔ ‖z‖ ≠ r := by
  simp

theorem transform_sub {r : ℝ} (hr : 0 ≤ r) {f g : ℂ → E}
    (hf : ContinuousOn f (Circle r)) (hg : ContinuousOn g (Circle r))
    {z : ℂ} (hz : z ∉ Circle r) :
    transform r (fun s => f s - g s) z = transform r f z - transform r g z := by
  have hh : z ∉ sphere (0 : ℂ) |r| := by simpa only [abs_of_nonneg hr] using hz
  simp only [transform, smul_sub,
    circleIntegral.integral_sub (show CircleIntegrable (fun s => (s - z)⁻¹ • f s) 0 r from by
      simpa only [zpow_neg_one] using (hf.circleIntegrable hr).sub_zpow_smul (-1) hh)
      (show CircleIntegrable (fun s => (s - z)⁻¹ • g s) 0 r from by
      simpa only [zpow_neg_one] using (hg.circleIntegrable hr).sub_zpow_smul (-1) hh)]

variable [CompleteSpace E]

theorem transform_disk {r : ℝ} (hr : 0 < r) {f : ℂ → E}
    (hc : ContinuousOn f (closedBall 0 r)) (hd : ∀ z ∈ ball 0 r, DifferentiableAt ℂ f z)
    {z : ℂ} (hz : ‖z‖ ≠ r) :
    transform r f z = if ‖z‖ < r then f z else 0 := by
  by_cases hz' : ‖z‖ < r
  · rw [ite_eq_left hz']
    exact two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      countable_empty (by simpa [mem_ball, dist_zero_right] using hz') hc
      (fun w hw => hd w hw.1)
  · rw [ite_eq_right hz']
    have hne : ∀ w ∈ closedBall (0 : ℂ) r, w - z ≠ 0 := by
      intro w hw he
      have hzw : w = z := sub_eq_zero.mp he
      subst w
      have hnorm : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hw
      exact hz (hnorm.antisymm (le_of_not_gt hz'))
    have hci : ContinuousOn (fun w => (w-z)⁻¹) (closedBall (0 : ℂ) r) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hne
    have hzero : (∮ w in C(0, r), (w-z)⁻¹ • f w) = 0 :=
      circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
        (hci.smul hc) (fun w hw =>
          ((differentiableAt_id.sub_const z).inv (hne w (ball_subset_closedBall hw.1))).smul
            (hd w hw.1))
    simp [transform, hzero]

theorem transform_const {r : ℝ} (hr : 0 < r) (c : E)
    {z : ℂ} (hz : ‖z‖ ≠ r) :
    transform r (fun _ => c) z = if ‖z‖ < r then c else 0 :=
  transform_disk hr continuousOn_const (fun _ _ => differentiableAt_const c) hz

theorem innerCircle_subset_closedAnnulus {r R : ℝ} (h : r ≤ R) :
    Circle r ⊆ closedBall 0 R \ ball 0 r := by
  intro z hz
  have hnorm : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right] using hz
  simpa [mem_closedBall, mem_ball, dist_zero_right, hnorm] using h

theorem outerCircle_subset_closedAnnulus {r R : ℝ} (h : r ≤ R) :
    Circle R ⊆ closedBall 0 R \ ball 0 r := by
  intro z hz
  have hnorm : ‖z‖ = R := by simpa [mem_sphere, dist_zero_right] using hz
  simpa [mem_closedBall, mem_ball, dist_zero_right, hnorm] using h

/-- The normalized difference of two contour integrals picks out the value
of a holomorphic function in the annulus. -/
theorem transform_annulus {r R : ℝ} (hr : 0 < r) (h : r < R) {f : ℂ → E}
    (hc : ContinuousOn f (closedBall 0 R \ ball 0 r))
    (hd : ∀ z ∈ ball 0 R \ closedBall 0 r, DifferentiableAt ℂ f z)
    {z : ℂ} (hzr : ‖z‖ ≠ r) (hzR : ‖z‖ ≠ R) :
    transform R f z - transform r f z = if r < ‖z‖ ∧ ‖z‖ < R then f z else 0 := by
  have hR := hr.trans h
  have hcr := hc.mono (innerCircle_subset_closedAnnulus h.le)
  have hcR := hc.mono (outerCircle_subset_closedAnnulus h.le)
  by_cases hz : r < ‖z‖ ∧ ‖z‖ < R
  · rw [ite_eq_left hz]
    have hzA : z ∈ ball (0 : ℂ) R \ closedBall 0 r := by
      simpa [mem_ball, mem_closedBall, dist_zero_right, not_le, and_comm] using hz
    have hm : (closedBall (0 : ℂ) R \ ball 0 r) ∈ 𝓝 z := by
      have hn := (isOpen_ball.sdiff isClosed_closedBall).mem_nhds hzA
      exact mem_of_superset hn (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall)
    have hdc : ContinuousOn (dslope f z) (closedBall 0 R \ ball 0 r) :=
      (continuousOn_dslope hm).mpr ⟨hc, hd z hzA⟩
    have he :
        (∮ w in C(0, R), dslope f z w) = ∮ w in C(0, r), dslope f z w :=
      circleIntegral_eq_of_differentiable_on_annulus_off_countable hr h.le
        (countable_singleton z) hdc (fun w hw =>
          (differentiableAt_dslope_of_ne (by simpa using hw.2)).mpr (hd w hw.1))
    have hform (ρ : ℝ) (hρ : 0 < ρ) (hρz : ‖z‖ ≠ ρ)
        (hf : ContinuousOn f (Circle ρ)) :
        transform ρ (fun w => f w - f z) z =
          (2 * Real.pi * I : ℂ)⁻¹ • ∮ w in C(0, ρ), dslope f z w := by
      unfold transform
      rw [circleIntegral.integral_congr hρ.le]
      intro w hw
      have hn : w ≠ z := by
        intro he
        subst w
        exact (not_mem_circle_iff.mpr hρz) hw
      rw [dslope_of_ne f hn, slope_def_module]
    have hdz : transform R (fun w => f w - f z) z = transform r (fun w => f w - f z) z := by
      rw [hform R hR hzR hcR, hform r hr hzr hcr, he]
    rw [transform_sub hR.le hcR continuousOn_const (not_mem_circle_iff.mpr hzR),
      transform_sub hr.le hcr continuousOn_const (not_mem_circle_iff.mpr hzr),
      transform_const hR _ hzR, transform_const hr _ hzr, ite_eq_left hz.2,
      ite_eq_right (not_lt_of_ge hz.1.le), sub_zero] at hdz
    exact sub_eq_of_eq_add (sub_eq_iff_eq_add.mp hdz |>.trans (add_comm _ _))
  · rw [ite_eq_right hz]
    have hne : ∀ w ∈ closedBall (0 : ℂ) R \ ball 0 r, w - z ≠ 0 := by
      intro w hw he
      have hzw : w = z := sub_eq_zero.mp he
      subst w
      have hnorm : ‖z‖ ≤ R ∧ r ≤ ‖z‖ := by
        simpa [mem_closedBall, mem_ball, dist_zero_right, not_lt] using hw
      exact hz ⟨lt_of_le_of_ne hnorm.2 hzr.symm, lt_of_le_of_ne hnorm.1 hzR⟩
    have hc' : ContinuousOn (fun w => (w-z)⁻¹ • f w) (closedBall 0 R \ ball 0 r) :=
      ((continuousOn_id.sub continuousOn_const).inv₀ hne).smul hc
    have hd' (w : ℂ) (hw : w ∈ ball (0 : ℂ) R \ closedBall 0 r) :
        DifferentiableAt ℂ (fun w => (w-z)⁻¹ • f w) w :=
      ((differentiableAt_id.sub_const z).inv
        (hne w (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall hw))).smul
        (hd w hw)
    have he := circleIntegral_eq_of_differentiable_on_annulus_off_countable hr h.le
      countable_empty hc' (fun w hw => hd' w hw.1)
    simp [transform, he]

/-- The exterior Cauchy representation for a function vanishing at infinity. -/
theorem transform_exterior {R : ℝ} (hR : 0 < R) {f : ℂ → E}
    (hc : ContinuousOn f (ball 0 R)ᶜ)
    (hd : ∀ z ∈ (closedBall 0 R)ᶜ, DifferentiableAt ℂ f z)
    (hi : Tendsto f (Bornology.cobounded ℂ) (𝓝 0))
    {z : ℂ} (hzR : ‖z‖ ≠ R) :
    -transform R f z = if R < ‖z‖ then f z else 0 := by
  have hsmall (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, ‖f w‖ < δ := by
    have he := hi (ball_mem_nhds (0 : E) hδ)
    filter_upwards [he] with w hw
    exact by simpa [mem_ball, dist_zero_right] using hw
  have hzero : ∀ ε : ℝ, 0 < ε →
      ‖transform R f z + (if R < ‖z‖ then f z else 0)‖ ≤ ε := by
    intro ε hε
    obtain ⟨S₀, _, hS₀⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp
      (hsmall (ε/2) (half_pos hε))
    let S := max (max (R+1) (2*‖z‖+1)) S₀
    have hSR : R < S := lt_of_lt_of_le (by linarith) (le_max_left _ _ |>.trans (le_max_left _ _))
    have hzS : ‖z‖ < S := by
      have ht : 2*‖z‖+1 ≤ S := (le_max_right _ _).trans (le_max_left _ _)
      linarith [norm_nonneg z]
    have hS0 : S₀ ≤ S := le_max_right _ _
    have he := transform_annulus hR hSR
      (hc.mono (fun _ hw => hw.2)) (fun w hw => hd w hw.2) hzR hzS.ne
    have hind : (if R < ‖z‖ ∧ ‖z‖ < S then f z else 0) =
        (if R < ‖z‖ then f z else 0) := by simp [hzS]
    rw [hind] at he
    rw [add_comm (transform R f z), ← eq_add_of_sub_eq he]
    have hbound : ‖transform S f z‖ ≤ (S/(S-‖z‖)) * (ε/2) :=
      transform_norm_le_of_distance (hR.trans hSR).le (sub_pos.mpr hzS)
        (fun w hw => (hS₀ (by
          have hn : ‖w‖ = S := by simpa [mem_sphere, dist_zero_right] using hw
          exact hS0.trans_eq hn.symm)).le)
        (fun w hw => by
          simpa [abs_of_pos (sub_pos.mpr hzS)] using norm_radius_gap_le hw z)
    have hcoef : S / (S - ‖z‖) ≤ 2 := by
      apply (div_le_iff₀ (sub_pos.mpr hzS)).mpr
      have ht : 2*‖z‖+1 ≤ S := (le_max_right _ _).trans (le_max_left _ _)
      linarith
    calc
      _ ≤ (S/(S-‖z‖)) * (ε/2) := hbound
      _ ≤ 2*(ε/2) := mul_le_mul_of_nonneg_right hcoef (half_pos hε).le
      _ = ε := by ring
  have hn : ‖transform R f z + (if R < ‖z‖ then f z else 0)‖ = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using hzero ε hε)
      (norm_nonneg _)
  exact neg_eq_of_add_eq_zero_right (norm_eq_zero.mp hn)

end InhomogeneousModels.BridgeRHP.Cauchy
