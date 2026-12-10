module

public import InhomogeneousModels.GraphDualityGeometry
public import InhomogeneousModels.GraphDualityAnalyticGeometry
public import InhomogeneousModels.GraphDualityCharacteristic
public import InhomogeneousModels.GraphDualityInversion
public import Mathlib.Order.Filter.AtTopBot.Finset

/-! Restricted recovery in Section 10. Domination by the actual packed-row
kernel supplies normal convergence on a disk containing a coefficient
contour. No injectivity claim is made for unrestricted fixed-level laws. -/
@[expose] public section

open Set Filter Metric
open scoped BigOperators Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.GraphDuality

private theorem alternantTerm_factor (a : Rates) {n : ℕ} (μ : W n → ℝ)
    (y : W n) (w : Fin n → ℂ) :
    alternantTerm a μ y w = vandermondeFactor w * ((μ y : ℂ) * basis a y w) := by
  rw [alternantTerm, evaluationDet, ← basis_det]
  push_cast
  unfold vandermondeFactor
  field_simp [rowH_cast_ne_zero a y]

private theorem continuous_alternantTerm (a : Rates) {n : ℕ} (μ : W n → ℝ)
    (y : W n) : Continuous (alternantTerm a μ y) := by
  have hV : Continuous (vandermondeFactor (n := n)) := by
    change Continuous (fun w : Fin n → ℂ => vandermondeFactor w)
    simp only [vandermondeFactor, Matrix.det_vandermonde]
    fun_prop
  have he : alternantTerm a μ y = fun w =>
      vandermondeFactor w * ((μ y : ℂ) * basis a y w) :=
    funext (alternantTerm_factor a μ y)
  rw [he]
  exact hV.mul (continuous_const.mul (continuous_basis a y))

private theorem separatelyAnalyticOn_alternantTerm (a : Rates) {n : ℕ}
    (μ : W n → ℝ) (y : W n) (S : Set ℂ) :
    SeparatelyAnalyticOn (alternantTerm a μ y) S := by
  intro w _ i
  have hu (j : Fin n) :
      AnalyticOnNhd ℂ (fun z => Function.update w i z j) univ := by
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using
        (analyticOnNhd_id : AnalyticOnNhd ℂ (id : ℂ → ℂ) univ)
    · simpa only [Function.update_of_ne hj] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => w j) univ)
  have hV : AnalyticOnNhd ℂ
      (fun z => vandermondeFactor (Function.update w i z)) univ := by
    simp only [vandermondeFactor, Matrix.det_vandermonde]
    apply Finset.analyticOnNhd_fun_prod
    intro j _
    apply Finset.analyticOnNhd_fun_prod
    intro k _
    exact (hu k).neg.sub (hu j).neg
  have he : (fun z => alternantTerm a μ y (Function.update w i z)) =
      fun z => vandermondeFactor (Function.update w i z) *
        ((μ y : ℂ) * basis a y (Function.update w i z)) :=
    funext (fun z => alternantTerm_factor a μ y _)
  rw [he]
  exact (hV.mul (analyticOnNhd_const.mul (analytic_basis_line a y w i))).mono (subset_univ _)

private theorem uniform_rowBox {a : Rates} {n : ℕ} {μ : W n → ℝ}
    {U : Set ℂ} {G : W n → ℝ} (hG : Summable G)
    (hbound : ∀ y (w : Fin n → ℂ), (∀ i, w i ∈ U) → ‖alternantTerm a μ y w‖ ≤ G y) :
    TendstoUniformlyOn
      (fun B w => ∑ y ∈ GraphDualityInversion.rowBox n B, alternantTerm a μ y w)
      (alternantTransform a μ) atTop {w | ∀ i, w i ∈ U} := by
  have hBox : Tendsto (GraphDualityInversion.rowBox n) atTop atTop :=
    (show Monotone (GraphDualityInversion.rowBox n) from
      fun _ _ h => GraphDualityInversion.rowBox_mono h).tendsto_atTop_finset
      (fun y => (GraphDualityInversion.eventually_mem_rowBox y).exists)
  have h := alternantTransform_uniform hG hbound
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  exact fun ε hε => hBox (h ε hε)

set_option maxHeartbeats 1000000 in
/-- Equality of the Section 10 transforms on the shifted unit-circle tuples
determines any two real row laws dominated by the packed-row kernel. The
factor contour is arbitrary within the displayed analytic rate domain. -/
theorem row_law_eq_of_domination_and_shifted_unitCircle
    {a : Rates} {R : ℝ} {C : Contour} (hR : a.spread < R)
    (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) {n : ℕ}
    (μ ν : W n → ℝ) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hμ : ∀ y, ‖μ y‖ ≤ c * ‖rowHKernel a C f (packedRow n) y‖)
    (hν : ∀ y, ‖ν y‖ ≤ d * ‖rowHKernel a C f (packedRow n) y‖)
    (heq : ∀ w : Fin n → ℂ, (∀ i, ‖1 - w i‖ = 1) →
      generatingTransform a μ w = generatingTransform a ν w) : μ = ν := by
  obtain ⟨O, I, L, r, hO, hI, hzero, htrace, hnest, hr, hr1, hratio⟩ :=
    exists_recovery_disk a R hR
  let b : ℂ := ((a.upper / 2 : ℝ) : ℂ)
  have hK (y : W n) : rowHKernel a C f (packedRow n) y =
      rowHKernel a O f (packedRow n) y := by
    unfold rowHKernel rowMinor
    simp_rw [toeplitz_contour_eq hC hO hf]
  obtain ⟨Gμ, hGμ, hboundμ⟩ := dominated_alternant_majorant hO hf
    (isCompact_closedBall b L) hnest hr hr1 hratio (packedRow n) μ hc
      (fun y => by simpa only [← hK y] using hμ y)
  obtain ⟨Gν, hGν, hboundν⟩ := dominated_alternant_majorant hO hf
    (isCompact_closedBall b L) hnest hr hr1 hratio (packedRow n) ν hd
      (fun y => by simpa only [← hK y] using hν y)
  have hAμ : SeparatelyAnalyticOn (alternantTransform a μ) (ball b L) :=
    separatelyAnalyticOn_tsum isOpen_ball
      (fun y => separatelyAnalyticOn_alternantTerm a μ y _)
      hGμ (fun y w hw => hboundμ y w (fun i => ball_subset_closedBall (hw i)))
  have hAν : SeparatelyAnalyticOn (alternantTransform a ν) (ball b L) :=
    separatelyAnalyticOn_tsum isOpen_ball
      (fun y => separatelyAnalyticOn_alternantTerm a ν y _)
      hGν (fun y w hw => hboundν y w (fun i => ball_subset_closedBall (hw i)))
  have hEq : ∀ w : Fin n → ℂ, (∀ i, w i ∈ ball b L) →
      alternantTransform a μ w = alternantTransform a ν w :=
    eqOn_pi_of_shifted_unitCircle hAμ hAν (convex_ball b L).isPreconnected
      isOpen_ball hzero (fun w hw => by
        rw [alternantTransform_eq_vandermonde, alternantTransform_eq_vandermonde,
          heq w (fun i => (hw i).2)])
  have hsub : GraphDualityInversion.traceProduct I n ⊆
      {w : Fin n → ℂ | ∀ i, w i ∈ closedBall b L} := by
    intro w hw i
    exact ball_subset_closedBall (htrace (hw i (mem_univ i)))
  have hcont : ContinuousOn (alternantTransform a μ)
      {w : Fin n → ℂ | ∀ i, w i ∈ closedBall b L} := by
    apply (alternantTransform_uniform hGμ hboundμ).continuousOn
    exact (Eventually.of_forall (fun s : Finset (W n) =>
      (continuous_finsetSum s (fun y _ => continuous_alternantTerm a μ y)).continuousOn)).frequently
  have huμ := (uniform_rowBox hGμ hboundμ).mono hsub
  have huν := ((uniform_rowBox hGν hboundν).mono hsub).congr_right
    (fun w hw => (hEq w (fun i => htrace (hw i (mem_univ i)))).symm)
  have hOf (g : Fin n → Fin n → ℂ) : Matrix.of g = g := by
    ext i j
    exact Matrix.of_apply g i j
  apply GraphDualityInversion.row_law_eq_of_tendstoUniformlyOn
    (a.spread_nonneg.trans_lt hR) hI μ ν (alternantTransform a μ) (hcont.mono hsub)
  · simpa only [alternantTerm, evaluationDet, Complex.ofReal_div, hOf] using huμ
  · simpa only [alternantTerm, evaluationDet, Complex.ofReal_div, hOf] using huν

/-- The restricted recovery statement for the actual torus family (121).
It applies to arbitrary real row families; positivity and coherence are
not required by the coefficient recovery step. -/
theorem rowFamily_eq_of_torusFamily_eq_of_domination
    {a : Rates} {R : ℝ} {C : Contour} (hR : a.spread < R)
    (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R))
    (μ ν : RowFamily) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hμ : ∀ n y, ‖μ n y‖ ≤ c * ‖rowHKernel a C f (packedRow (n + 1)) y‖)
    (hν : ∀ n y, ‖ν n y‖ ≤ d * ‖rowHKernel a C f (packedRow (n + 1)) y‖)
    (heq : torusFamily a μ = torusFamily a ν) : μ = ν := by
  funext n
  apply row_law_eq_of_domination_and_shifted_unitCircle hR hC hf
    (μ n) (ν n) hc hd (hμ n) (hν n)
  intro w hw
  let z : KM.PrefixProbability.Prefix Circle n := fun j =>
    ⟨1 - w ((prefixIndex n).symm j), mem_sphere_zero_iff_norm.mpr (hw _)⟩
  have hz : (fun i => 1 - torusCoordinates z i) = w := by
    funext i
    simp only [torusCoordinates, z, Equiv.symm_apply_apply]
    ring
  have h := congrFun (congrFun heq n) z
  simpa only [torusFamily, hz] using h

                                                                  
                                                                      
                                                                      
theorem rowFamily_eq_symbolFamily_of_domination
    {a : Rates} {R : ℝ} {C : Contour} (hR : a.spread < R)
    (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R))
    (μ : RowFamily) (c : ℝ) (hc : 0 ≤ c)
    (hμ : ∀ n y, ‖μ n y‖ ≤ c * ‖symbolFamily a C f n y‖)
    (heq : torusFamily a μ = torusFamily a (symbolFamily a C f)) :
    μ = symbolFamily a C f := by
  have hreal (n : ℕ) (y : W (n + 1)) :
      ‖symbolFamily a C f n y‖ ≤ ‖rowHKernel a C f (packedRow (n + 1)) y‖ := by
    exact Complex.abs_re_le_norm _
  apply rowFamily_eq_of_torusFamily_eq_of_domination hR hC hf μ
    (symbolFamily a C f) hc (show (0 : ℝ) ≤ 1 by norm_num)
  · exact fun n y => (hμ n y).trans (mul_le_mul_of_nonneg_left (hreal n y) hc)
  · simpa only [one_mul] using hreal
  · exact heq

end InhomogeneousModels.GraphDuality
