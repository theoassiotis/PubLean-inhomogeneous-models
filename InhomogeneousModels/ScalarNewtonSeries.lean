module

public import InhomogeneousModels.ScalarDeformation
public import InhomogeneousModels.ScalarContourParameters
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

open Set Filter
open scoped BigOperators Topology

noncomputable section

namespace InhomogeneousModels

/-- The partial sum in (34), with the coefficients from (30). -/
def newtonPartial (a : Rates) (C : Contour) (f : ℂ → ℂ) (n : ℕ) (u : ℂ) : ℂ :=
  ∑ m ∈ Finset.range n, p a m u * toeplitz a C f 0 m

private theorem newton_step_kernel (a : Rates) (n : ℕ) {u w : ℂ}
    (hwu : w ≠ u) (hpn : p a n w ≠ 0) (hpn' : p a (n + 1) w ≠ 0) :
    (w - u)⁻¹ * (p a n u / p a n w - p a (n + 1) u / p a (n + 1) w) =
      p a n u * (-(a.atSite n : ℂ)⁻¹) / p a (n + 1) w := by
  have hfactor : 1 - w / (a.atSite n : ℂ) ≠ 0 := by
    rw [p_succ] at hpn'
    exact right_ne_zero_of_mul hpn'
  have haw : (a.atSite n : ℂ) - w ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he, div_self (a.atSite_ne_zero n), sub_self] at hfactor
    exact hfactor rfl
  rw [p_succ a n u, p_succ a n w]
  field_simp [a.atSite_ne_zero n, sub_ne_zero.mpr hwu, hpn, hfactor, haw]
  ring

private theorem continuousOn_newton_integrand {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : ContinuousOn f C.trace)
    {u : ℂ} (hu : u ∈ C.inside) (n : ℕ) :
    ContinuousOn (fun w => f w * (w - u)⁻¹ * (p a n u / p a n w)) C.trace := by
  have hinv : ContinuousOn (fun w => (w - u)⁻¹) C.trace := by
    have hsub : ContinuousOn (fun w => w - u) C.trace := continuousOn_id.sub continuousOn_const
    exact hsub.inv₀ (fun w hw => sub_ne_zero.mpr (fun he => hu.1 (he ▸ hw)))
  exact (hf.mul hinv).mul (continuousOn_const.div (differentiable_p a n).continuous.continuousOn
    (fun _ hw => p_ne_zero_on_trace hC n hw))

/-- The Cauchy-integral remainder of the finite Newton sum. The proof telescopes
the rate factors before passing to a limit. -/
theorem newton_remainder_integral {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R))
    {u : ℂ} (hu : u ∈ C.inside) (n : ℕ) :
    f u - newtonPartial a C f n u =
      C.integral (fun w => f w * (w - u)⁻¹ * (p a n u / p a n w)) := by
  have hCtrace : C.trace ⊆ halfPlane R := fun _ hz => hC.1 (Or.inl hz)
  induction n with
  | zero =>
    simpa [newtonPartial] using
      (C.integral_mul_inv_sub (convex_halfPlane R) (isOpen_halfPlane R) hCtrace hu
        (hC.1 (Or.inr hu)) hf).symm
  | succ n ih =>
    let d : ℂ → ℂ := fun w => (p a n u * (-(a.atSite n : ℂ)⁻¹)) * (f w / p a (n + 1) w)
    have hterm : p a n u * toeplitz a C f 0 n = C.integral d := by
      rw [toeplitz, C.integral_const_mul]
      have heq : (fun w => p a 0 w / p a (n + 1) w * f w) =
          (fun w => f w / p a (n + 1) w) := by
        funext w
        simp only [p_zero, div_eq_mul_inv, one_mul, mul_comm]
      rw [heq, mul_assoc]
    have hcont : ContinuousOn d C.trace :=
      continuousOn_const.mul ((hf.continuousOn.mono hCtrace).div
        (differentiable_p a (n + 1)).continuous.continuousOn
        (fun _ hw => p_ne_zero_on_trace hC (n + 1) hw))
    simp only [newtonPartial, Finset.sum_range_succ, ← sub_sub]
    rw [← newtonPartial, ih, hterm, ← C.integral_sub
      (f := fun w => f w * (w - u)⁻¹ * (p a n u / p a n w))
      (continuousOn_newton_integrand hC (hf.continuousOn.mono hCtrace) hu n) hcont]
    apply C.integral_congr
    intro w hw
    have h := newton_step_kernel a n (u := u) (w := w) (fun he => hu.1 (he ▸ hw))
      (p_ne_zero_on_trace hC n hw) (p_ne_zero_on_trace hC (n + 1) hw)
    change f w * (w - u)⁻¹ * (p a n u / p a n w) - d w =
      f w * (w - u)⁻¹ * (p a (n + 1) u / p a (n + 1) w)
    unfold d
    rw [show p a n u * (-(a.atSite n : ℂ)⁻¹) * (f w / p a (n + 1) w) =
      f w * ((p a n u * (-(a.atSite n : ℂ)⁻¹)) / p a (n + 1) w) by
        simp only [div_eq_mul_inv]; ring, ← h]
    ring

/-- The product estimate (33) for the Newton basis. -/
theorem norm_p_div_le_pow (a : Rates) {u w : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ k, ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖)
    (hw : ∀ k, w ≠ (a.atSite k : ℂ)) (n : ℕ) :
    ‖p a n u / p a n w‖ ≤ r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlinear (z : ℂ) : 1 - z / (a.atSite n : ℂ) =
        -(z - (a.atSite n : ℂ)) / (a.atSite n : ℂ) := by
      field_simp [a.atSite_ne_zero n]
      ring
    have hfactor : ‖(1 - u / (a.atSite n : ℂ)) / (1 - w / (a.atSite n : ℂ))‖ ≤ r := by
      have ha : 0 < ‖(a.atSite n : ℂ)‖ := norm_pos_iff.mpr (a.atSite_ne_zero n)
      have hwpos : 0 < ‖w - (a.atSite n : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hw n))
      simp only [hlinear, norm_div, norm_neg]
      rw [div_div_div_cancel_right₀ ha.ne']
      exact (div_le_iff₀ hwpos).mpr (h n)
    rw [p_succ, p_succ, mul_div_mul_comm, norm_mul, pow_succ]
    exact mul_le_mul ih hfactor (norm_nonneg _) (pow_nonneg hr _)

/-- The strict ratio bound places the evaluation point on the same side
of the contour as any enclosed reference node. -/
theorem Contour.mem_inside_of_dist_le_mul (C : Contour) {b u : ℂ} (hb : b ∈ C.inside)
    {r : ℝ} (hr : r < 1) (h : ∀ w ∈ C.trace, ‖u - b‖ ≤ r * ‖w - b‖) :
    u ∈ C.inside := by
  let D := Metric.closedBall b (dist b u)
  have hu : u ∈ D := by rw [Metric.mem_closedBall, dist_comm]
  have hbD : b ∈ D := Metric.mem_closedBall_self dist_nonneg
  have hD : D ⊆ C.traceᶜ := by
    intro w hwD hwC
    have hpos : 0 < ‖w - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hb.1 (he ▸ hwC)))
    have hlt : ‖u - b‖ < ‖w - b‖ := (h w hwC).trans_lt (mul_lt_of_lt_one_left hpos hr)
    have hle : ‖w - b‖ ≤ ‖u - b‖ := by
      simpa [D, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev b u] using hwD
    exact (not_lt_of_ge hle) hlt
  refine ⟨hD hu, ?_⟩
  rcases C.positive u (hD hu) with hz | hz
  · let W : ℂ → ℝ := fun z => (winding C.curve z).re
    have hW : ContinuousOn W D := Complex.continuous_re.comp_continuousOn
      (C.continuousOn_winding.mono hD)
    have huW : W u = 0 := by simp [W, hz]
    have hbW : W b = 1 := by simp [W, hb.2]
    have hI : (1 / 2 : ℝ) ∈ Icc (W u) (W b) := by rw [huW, hbW]; norm_num
    obtain ⟨z, hzD, hzW⟩ := (convex_closedBall b (dist b u)).isPreconnected.intermediate_value
      hu hbD hW hI
    rcases C.positive z (hD hzD) with hzero | hone
    · norm_num [W, hzero] at hzW
    · norm_num [W, hone] at hzW
  · exact hz

/-- The uniform remainder estimate on a compact set enclosed by the
coefficient contour, under the distance-ratio bound (33). -/
theorem newton_remainder_bound {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R))
    {U : Set ℂ} (hUc : IsCompact U) (hU : U ⊆ C.inside) {r : ℝ} (hr : 0 ≤ r)
    (hdist : ∀ u ∈ U, ∀ w ∈ C.trace, ∀ k,
      ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n u, u ∈ U → ‖f u - newtonPartial a C f n u‖ ≤ K * r ^ n := by
  let A := C.trace ×ˢ U
  let F : ℂ × ℂ → ℂ := fun z => f z.1 * (z.1 - z.2)⁻¹
  have hCtrace : C.trace ⊆ halfPlane R := fun _ hz => hC.1 (Or.inl hz)
  have hcont : ContinuousOn F A := by
    have hsub : ContinuousOn (fun z : ℂ × ℂ => z.1 - z.2) A :=
      (continuous_fst.sub continuous_snd).continuousOn
    exact ((hf.continuousOn.mono hCtrace).comp continuous_fst.continuousOn
      (fun _ hz => hz.1)).mul (hsub.inv₀ (fun z hz =>
        sub_ne_zero.mpr (fun he => (hU hz.2).1 (he ▸ hz.1))))
  obtain ⟨B, hB⟩ := (C.isCompact_trace.prod hUc).exists_bound_of_continuousOn hcont
  let L : ℝ := (∫ t in 0..1, ‖deriv C.curve t‖) / ‖twoPiI‖
  have hL : 0 ≤ L := div_nonneg (intervalIntegral.integral_nonneg_of_forall zero_le_one
    (fun _ => norm_nonneg _)) (norm_nonneg _)
  refine ⟨L * max B 0, mul_nonneg hL (le_max_right _ _), ?_⟩
  intro n u hu
  rw [newton_remainder_integral hC hf (hU hu)]
  rw [mul_assoc]
  apply C.norm_integral_le
  intro w hw
  simp only [norm_mul]
  rw [← norm_mul (f w)]
  refine mul_le_mul ((hB (w, u) ⟨hw, hu⟩).trans (le_max_left _ _))
    (norm_p_div_le_pow a hr (hdist u hu w hw) (fun k he => (hC.2 k).1 (he ▸ hw)) n)
    (norm_nonneg _) (le_max_right _ _)

/-- Newton expansion (34), with a uniform geometric majorant and uniform
convergence on the indicated compact set. -/
theorem newton_series {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R))
    {U : Set ℂ} (hUc : IsCompact U) (hU : U ⊆ C.inside) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hdist : ∀ u ∈ U, ∀ w ∈ C.trace, ∀ k,
      ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖) :
    TendstoUniformlyOn (newtonPartial a C f) f atTop U ∧
      ∀ u ∈ U, Summable (fun n => ‖p a n u * toeplitz a C f 0 n‖) ∧
        HasSum (fun n => p a n u * toeplitz a C f 0 n) (f u) := by
  obtain ⟨K, _, hK⟩ := newton_remainder_bound hC hf hUc hU hr hdist
  have hlim : Tendsto (fun n : ℕ => K * r ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul K
  have huni : TendstoUniformlyOn (newtonPartial a C f) f atTop U := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn u hu
    rw [dist_eq_norm]
    exact (hK n u hu).trans_lt hn
  refine ⟨huni, ?_⟩
  intro u hu
  have hsum : Summable (fun n => ‖p a n u * toeplitz a C f 0 n‖) := by
    apply (summable_geometric_of_lt_one hr hr').mul_left (K + K * r) |>.of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro n
    have hterm : p a n u * toeplitz a C f 0 n =
        (f u - newtonPartial a C f n u) - (f u - newtonPartial a C f (n + 1) u) := by
      simp only [newtonPartial, Finset.sum_range_succ]
      ring
    calc
      _ ≤ K * r ^ n + K * r ^ (n + 1) := by
        rw [hterm]
        exact (norm_sub_le _ _).trans (add_le_add (hK n u hu) (hK (n + 1) u hu))
      _ = (K + K * r) * r ^ n := by rw [pow_succ]; ring
  exact ⟨hsum, (hasSum_iff_tendsto_nat_of_summable_norm hsum).2 (huni.tendsto_at hu)⟩

/-- The expansion in Lemma 3.3. Only the explicit distance-ratio bound and
the stated enclosure of the rates are needed to enclose the evaluation set. -/
theorem lemma33_newtonExpansion {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R))
    {U : Set ℂ} (hUc : IsCompact U) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hdist : ∀ u ∈ U, ∀ w ∈ C.trace, ∀ k,
      ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖) :
    TendstoUniformlyOn (newtonPartial a C f) f atTop U ∧
      ∀ u ∈ U, Summable (fun n => ‖p a n u * toeplitz a C f 0 n‖) ∧
        HasSum (fun n => p a n u * toeplitz a C f 0 n) (f u) :=
  newton_series hC hf hUc (fun _ hu => C.mem_inside_of_dist_le_mul (hC.2 0) hr'
    (fun w hw => hdist _ hu w hw 0)) hr hr' hdist

end InhomogeneousModels
