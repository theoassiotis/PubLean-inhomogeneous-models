module

public import InhomogeneousModels.ScalarNewton
public import InhomogeneousModels.ScalarNewtonSeries
public import InhomogeneousModels.ScalarGeometry

@[expose] public section

open Set Filter
open scoped BigOperators Topology

noncomputable section

namespace InhomogeneousModels

private theorem toeplitz_zero_eq_integral (a : Rates) (C : Contour)
    (F g : ℂ → ℂ) (y : ℕ) :
    toeplitz a C (fun z => F z * g z) 0 y =
      -(a.atSite y : ℂ)⁻¹ * C.integral (fun z => F z * (g z / p a (y + 1) z)) := by
  unfold toeplitz
  congr 1
  congr 1
  funext z
  simp only [p_zero, div_eq_mul_inv]
  ring

private theorem tendsto_toeplitz_mul_of_uniformlyOn {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {f g : ℂ → ℂ}
    (hF : ∀ n, ContinuousOn (F n) C.trace) (hf : ContinuousOn f C.trace)
    (hg : ContinuousOn g C.trace) (hlim : TendstoUniformlyOn F f l C.trace) (y : ℕ) :
    Tendsto (fun n => toeplitz a C (fun z => F n z * g z) 0 y) l
      (𝓝 (toeplitz a C (fun z => f z * g z) 0 y)) := by
  simp only [toeplitz_zero_eq_integral]
  apply Tendsto.const_mul
  let G : ℂ → ℂ := fun z => g z / p a (y + 1) z
  have hG : ContinuousOn G C.trace := hg.div (differentiable_p a (y + 1)).continuous.continuousOn
    (fun _ hz => p_ne_zero_on_trace hC (y + 1) hz)
  obtain ⟨M, hM⟩ := C.isCompact_trace.exists_bound_of_continuousOn hG
  let L : ℝ := (∫ t in 0..1, ‖deriv C.curve t‖) / ‖twoPiI‖
  have hL : 0 ≤ L := div_nonneg (intervalIntegral.integral_nonneg_of_forall zero_le_one
    (fun _ => norm_nonneg _)) (norm_nonneg _)
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε / (L * B + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with n hn
  rw [dist_comm, dist_eq_norm, ← C.integral_sub
    (f := fun z => f z * G z) (g := fun z => F n z * G z) (hf.mul hG) ((hF n).mul hG)]
  have hbound : ‖C.integral (fun z => f z * G z - F n z * G z)‖ ≤ L * (δ * B) := by
    apply C.norm_integral_le
    intro z hz
    rw [← sub_mul, norm_mul]
    have hdist : ‖f z - F n z‖ < δ := by simpa only [dist_eq_norm] using hn z hz
    exact mul_le_mul hdist.le ((hM z hz).trans (le_max_left _ _)) (norm_nonneg _) hδ.le
  refine hbound.trans_lt ?_
  have hden : 0 < L * B + 1 := by positivity
  rw [show L * (δ * B) = ε * (L * B) / (L * B + 1) by unfold δ; ring]
  apply (div_lt_iff₀ hden).2
  nlinarith

/-- Lemma 3.4's integral computation: deform to the inner contour, insert
the Newton series of the first symbol times its row polynomial, deform back. -/
theorem toeplitz_compose_of_nested_contours {a : Rates} {R : ℝ} {C D : Contour}
    (hC : RateContour a R C) (hD : RateContour a R D) {U : Set ℂ}
    (hUc : IsCompact U) (hDU : D.trace ⊆ U) (hUC : U ⊆ C.inside)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hdist : ∀ u ∈ U, ∀ w ∈ C.trace, ∀ k,
      ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R))
    (hg : DifferentiableOn ℂ g (halfPlane R)) (x y : ℕ) :
    compose (toeplitz a C f) (toeplitz a C g) x y =
      toeplitz a C (fun z => f z * g z) x y := by
  let F : ℂ → ℂ := fun z => p a x z * f z
  have hF : DifferentiableOn ℂ F (halfPlane R) := (differentiable_p a x).differentiableOn.mul hf
  have hDtrace : D.trace ⊆ halfPlane R := fun _ hz => hD.1 (Or.inl hz)
  let S : ℕ → ℂ := fun n => toeplitz a D (fun z => newtonPartial a C F n z * g z) 0 y
  have hS : Tendsto S atTop (𝓝 (toeplitz a D (fun z => F z * g z) 0 y)) := by
    apply tendsto_toeplitz_mul_of_uniformlyOn hD
      (hf := hF.continuousOn.mono hDtrace) (hg := hg.continuousOn.mono hDtrace)
    · intro n
      apply continuousOn_finsetSum
      intro m _
      exact (differentiable_p a m).continuous.continuousOn.mul continuousOn_const
    · exact (newton_series hC hF hUc hUC hr hr' hdist).1.mono hDU
  have hconst : S =ᶠ[atTop] (fun _ => compose (toeplitz a C f) (toeplitz a C g) x y) := by
    filter_upwards [eventually_ge_atTop (y + 1)] with n hn
    unfold S newtonPartial
    rw [toeplitz_symbol_p_sum hD _ (hg.continuousOn.mono hDtrace)]
    simp_rw [show ∀ m, toeplitz a C F 0 m = toeplitz a C f x m from
      fun m => toeplitz_mul_p_left a C f x m, ← toeplitz_contour_eq hC hD hg]
    rw [compose, tsum_eq_sum]
    intro m hm
    have hm' : n ≤ m := Nat.le_of_not_gt (fun h => hm (Finset.mem_range.mpr h))
    rw [toeplitz_eq_zero_of_lt hC hg (show y < m by omega), mul_zero]
  have hlimit := tendsto_nhds_unique (tendsto_const_nhds.congr' hconst.symm) hS
  rw [hlimit]
  rw [show (fun z => F z * g z) = (fun z => p a x z * (f z * g z)) by funext z; exact mul_assoc _ _ _,
    toeplitz_mul_p_left]
  exact toeplitz_contour_eq hD hC (hf.mul hg) x y

/-- Scalar composition (37) on every admissible coefficient contour. -/
theorem lemma34 : Lemma34 := by
  intro a R C hR hC f g hf hg x y
  obtain ⟨E, D, U, r, hE, hD, hUc, hDU, _, _, hUE, hr, hr', hdist⟩ :=
    exists_nested_rateContours a R hR
  have hTf : toeplitz a C f = toeplitz a E f := funext (fun x => funext (toeplitz_contour_eq hC hE hf x))
  have hTg : toeplitz a C g = toeplitz a E g := funext (fun x => funext (toeplitz_contour_eq hC hE hg x))
  rw [hTf, hTg]
  exact (toeplitz_compose_of_nested_contours hE hD hUc hDU hUE hr hr' hdist hf hg x y).trans
    (toeplitz_contour_eq hE hC (hf.mul hg) x y)

/-- The normalization in Lemma 3.5, with absolute convergence of each row. -/
theorem lemma35 {a : Rates} {R : ℝ} {C : Contour} (hR : 0 < R) (hC : RateContour a R C)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R)) (x : ℕ) :
    Summable (fun y => ‖toeplitz a C f x y‖) ∧ HasSum (toeplitz a C f x) (f 0) := by
  obtain ⟨D, r, hD, hzero, hr, hr', hdist⟩ := exists_newtonContour_at_zero a R hR
  let F : ℂ → ℂ := fun z => p a x z * f z
  have hF : DifferentiableOn ℂ F (halfPlane R) := (differentiable_p a x).differentiableOn.mul hf
  have hd : ∀ (u : ℂ) (_ : u ∈ ({0} : Set ℂ)) w, w ∈ D.trace → ∀ k,
      ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖ := by
    intro u hu w hw k
    have hu' : u = 0 := hu
    simpa only [hu', zero_sub, norm_neg] using hdist w hw k
  have h := (newton_series hD hF isCompact_singleton (singleton_subset_iff.mpr hzero)
    hr hr' hd).2 0 (mem_singleton 0)
  have hp (n : ℕ) : p a n 0 = 1 := by simp [p]
  have hcoef (n : ℕ) : toeplitz a D F 0 n = toeplitz a C f x n :=
    (toeplitz_mul_p_left a D f x n).trans (toeplitz_contour_eq hD hC hf x n)
  simpa only [hp, one_mul, hcoef, F] using h

end InhomogeneousModels
