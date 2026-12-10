module

public import InhomogeneousModels.BesselRateRatio
public import InhomogeneousModels.BesselRateTail
public import InhomogeneousModels.ScalarContourParameters

/-! Elementary bounded uniform-convergence operations and continuous contour
integration used in the Section 14 kernel limit. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter Set MeasureTheory
namespace InhomogeneousModels
namespace BesselKernelLimit

/-- Multiplication preserves uniform convergence when both limits are bounded
on the integration set. No global uniform continuity of multiplication is used. -/
theorem uniform_mul {T : Type*} {K : Set T} {F G : ℕ → T → ℂ} {f g : T → ℂ}
    (hF : TendstoUniformlyOn F f atTop K) (hG : TendstoUniformlyOn G g atTop K)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ x ∈ K, ‖f x‖ ≤ A) (hg : ∀ x ∈ K, ‖g x‖ ≤ B) :
    TendstoUniformlyOn (fun N x => F N x * G N x) (fun x => f x * g x) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let C := A + B + 1
  have hC : 0 < C := by dsimp [C]; linarith
  let η := min 1 (ε / (2 * C))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hF η hη,
    Metric.tendstoUniformlyOn_iff.mp hG η hη] with N hNF hNG
  intro x hx
  have hF' : ‖F N x - f x‖ ≤ η := by simpa only [dist_eq_norm, norm_sub_rev] using (hNF x hx).le
  have hG' : ‖G N x - g x‖ ≤ η := by simpa only [dist_eq_norm, norm_sub_rev] using (hNG x hx).le
  have hGN : ‖G N x‖ ≤ B + 1 := by
    have ht := norm_add_le (G N x - g x) (g x)
    simp only [sub_add_cancel] at ht
    have hh : η ≤ 1 := min_le_left _ _
    linarith [hg x hx]
  have he : F N x * G N x - f x * g x = (F N x - f x) * G N x + f x * (G N x - g x) := by ring
  have hnorm : ‖F N x * G N x - f x * g x‖ ≤ C * η := by
    rw [he]
    apply (norm_add_le _ _).trans
    simp only [norm_mul]
    calc
      _ ≤ η * (B + 1) + A * η := add_le_add
        (mul_le_mul hF' hGN (norm_nonneg _) hη.le)
        (mul_le_mul (hf x hx) hG' (norm_nonneg _) hA)
      _ = _ := by dsimp [C]; ring
  have hηε : η ≤ ε / (2 * C) := min_le_right _ _
  have hCη : C * η ≤ ε / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp hηε
    linarith
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt (le_trans hnorm hCη) (by linarith)

/-- Uniform division near the constant 1, used only for the finite-offset
corrections, whose nonvanishing is checked by the same estimate. -/
theorem uniform_div_one {T : Type*} {K : Set T} {F G : ℕ → T → ℂ}
    (hF : TendstoUniformlyOn F (fun _ => 1) atTop K)
    (hG : TendstoUniformlyOn G (fun _ => 1) atTop K) :
    TendstoUniformlyOn (fun N x => F N x / G N x) (fun _ => 1) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let η := min (1 / 2) (ε / 8)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hF η hη,
    Metric.tendstoUniformlyOn_iff.mp hG η hη] with N hNF hNG
  intro x hx
  have hF' : ‖F N x - 1‖ ≤ η := by simpa only [dist_eq_norm, norm_sub_rev] using (hNF x hx).le
  have hG' : ‖G N x - 1‖ ≤ η := by simpa only [dist_eq_norm, norm_sub_rev] using (hNG x hx).le
  have hh : η ≤ 1 / 2 := min_le_left _ _
  have he := BesselRateLimit.norm_div_sub_one_le (A := F N x) (hG'.trans hh)
  have hηε : η ≤ ε / 8 := min_le_right _ _
  rw [dist_comm, dist_eq_norm]
  exact he.trans_lt (by linarith)

                                                                         
                                                                              
theorem contour_integral_tendsto (C : Contour) {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : TendstoUniformlyOn F f atTop C.trace)
    (hFc : ∀ᶠ N in atTop, ContinuousOn (F N) C.trace) (hfc : ContinuousOn f C.trace) :
    Tendsto (fun N => C.integral (F N)) atTop (𝓝 (C.integral f)) := by
  let L := (∫ t in (0 : ℝ)..1, ‖deriv C.curve t‖) / ‖twoPiI‖
  have hL : 0 ≤ L := div_nonneg
    (intervalIntegral.integral_nonneg zero_le_one (fun _ _ => norm_nonneg _)) (norm_nonneg _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / (2 * (L + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  filter_upwards [hFc, Metric.tendstoUniformlyOn_iff.mp hF η hη] with N hc hN
  rw [dist_eq_norm, ← C.integral_sub hc hfc]
  have hbound := C.norm_integral_le (f := fun z => F N z - f z) (M := η) (fun z hz => by
    simpa only [dist_eq_norm, norm_sub_rev] using (hN z hz).le)
  apply hbound.trans_lt
  have hh : L * η < ε := by
    change L * (ε / (2 * (L + 1))) < ε
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 2 * (L + 1))).mpr
    nlinarith
  exact hh

/-- The normalized iterated contour integral, with the outer variable first. -/
def doubleContourIntegral (C I : Contour) (F : ℂ × ℂ → ℂ) : ℂ :=
  C.integral (fun z => I.integral (fun v => F (z, v)))

/-- Uniform convergence on the product of the fixed traces passes through
both contour integrals. This is the limit exchange used after (147). -/
theorem doubleContourIntegral_tendsto (C I : Contour) {F : ℕ → ℂ × ℂ → ℂ} {f : ℂ × ℂ → ℂ}
    (hF : TendstoUniformlyOn F f atTop (C.trace ×ˢ I.trace))
    (hFc : ∀ᶠ N in atTop, ContinuousOn (F N) (C.trace ×ˢ I.trace))
    (hfc : ContinuousOn f (C.trace ×ˢ I.trace)) :
    Tendsto (fun N => doubleContourIntegral C I (F N)) atTop (𝓝 (doubleContourIntegral C I f)) := by
  apply contour_integral_tendsto C
  · let L := (∫ t in (0 : ℝ)..1, ‖deriv I.curve t‖) / ‖twoPiI‖
    have hL : 0 ≤ L := div_nonneg
      (intervalIntegral.integral_nonneg zero_le_one (fun _ _ => norm_nonneg _)) (norm_nonneg _)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    let η := ε / (2 * (L + 1))
    have hη : 0 < η := div_pos hε (by positivity)
    filter_upwards [hFc, Metric.tendstoUniformlyOn_iff.mp hF η hη] with N hc hN
    intro z hz
    have hNvc : ContinuousOn (fun v => F N (z, v)) I.trace :=
      hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hv => ⟨hz, hv⟩)
    have hfvc : ContinuousOn (fun v => f (z, v)) I.trace :=
      hfc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hv => ⟨hz, hv⟩)
    rw [dist_comm, dist_eq_norm, ← I.integral_sub hNvc hfvc]
    apply (I.norm_integral_le (M := η) (fun v hv => by
      simpa only [dist_eq_norm, norm_sub_rev] using (hN (z, v) ⟨hz, hv⟩).le)).trans_lt
    change L * (ε / (2 * (L + 1))) < ε
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 2 * (L + 1))).mpr
    nlinarith
  · filter_upwards [hFc] with N hN
    exact I.continuousOn_integral _ hN
  · exact I.continuousOn_integral _ hfc

end BesselKernelLimit
end InhomogeneousModels
