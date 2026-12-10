module

public import InhomogeneousModels.GraphDualityCharacteristic
public import InhomogeneousModels.GraphDualityCoherenceFactors
public import InhomogeneousModels.GraphDualityAnalyticCancellation

/-! The factorization (122) on the closed unit polydisk. The source
Cauchy–Binet identity is first proved near zero with its Vandermonde
factor, continued one coordinate at a time, and then cancelled by density. -/
@[expose] public section

open Set Filter Metric
open scoped BigOperators Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.GraphDuality

open KM.FactorizationExtremality KM.PrefixProbability KM.TorusCharacteristic
open DetStructures.Multilevel.InitialPrefix (countingPMF)

private theorem closedBall_one_subset_halfPlane {R : ℝ} (hR : 0 < R) :
    closedBall (1 : ℂ) 1 ⊆ halfPlane R := by
  intro w hw
  have hn : ‖w-1‖ ≤ 1 := mem_closedBall_iff_norm.mp hw
  have hr := (Complex.abs_re_le_norm (w-1)).trans hn
  have hlo := (abs_le.mp hr).1
  change -R < w.re
  simp only [Complex.sub_re, Complex.one_re] at hlo
  linarith

private theorem separatelyAnalytic_vandermondeFactor {n : ℕ} (S : Set ℂ) :
    SeparatelyAnalyticOn (vandermondeFactor (n := n)) S := by
  intro x hx i
  have hcoord (j : Fin n) : AnalyticOnNhd ℂ (fun z => -(Function.update x i z j)) S := by
    by_cases hj : j=i
    · subst j
      simp only [Function.update_self]
      have hh := (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) S).sub
        (analyticOnNhd_id : AnalyticOnNhd ℂ (id : ℂ → ℂ) S)
      convert hh using 1
      funext z
      simp
    · simpa only [Function.update_of_ne hj] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => -x j) S)
  simp only [vandermondeFactor, Matrix.det_vandermonde]
  apply Finset.analyticOnNhd_fun_prod
  intro j _
  apply Finset.analyticOnNhd_fun_prod
  intro k _
  exact (hcoord k).sub (hcoord j)

private theorem separatelyAnalytic_product {n : ℕ} {R : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) {S : Set ℂ} (hS : S ⊆ halfPlane R) :
    SeparatelyAnalyticOn (fun w : Fin n → ℂ => ∏ i, f (w i)) S := by
  intro x hx i
  apply Finset.analyticOnNhd_fun_prod
  intro j _
  by_cases hj : j=i
  · subst j
    simpa only [Function.update_self] using
      (hf.analyticOnNhd (isOpen_halfPlane R)).mono hS
  · simpa only [Function.update_of_ne hj] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => f (x j)) S)

/-- The transform (121) is analytic in every individual variable inside
the shifted unit disk, by its positive-coefficient modulus bound. -/
theorem generatingTransform_separatelyAnalyticOn (a : Rates) (ha : 1 ≤ a.lower) {n : ℕ}
    (μ : W n → ℝ) (hμ : Summable (fun y => ‖μ y‖)) :
    SeparatelyAnalyticOn (generatingTransform a μ) (ball (1 : ℂ) 1) := by
  refine separatelyAnalyticOn_tsum isOpen_ball ?_ hμ ?_
  · intro y x hx i
    exact analyticOnNhd_const.mul ((analytic_basis_line a y x i).mono (subset_univ _))
  · intro y w hw
    exact generatingTerm_le_of_closedBall a ha μ y w
      (fun i => ball_subset_closedBall (hw i))

private theorem rowHKernel_contour_eq {a : Rates} {R : ℝ} {C D : Contour}
    (hC : RateContour a R C) (hD : RateContour a R D) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) {n : ℕ} (x y : W n) :
    rowHKernel a C f x y = rowHKernel a D f x y := by
  unfold rowHKernel rowMinor
  congr 2
  ext i j
  exact toeplitz_contour_eq hC hD hf _ _

/-- The Cauchy–Binet calculation gives the factorized transform in a
neighborhood of the source point (w=0), before Vandermonde cancellation. -/
theorem packed_vandermonde_factorization_near_zero {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) {n : ℕ}
    (μ : W n → ℝ) (hμ : ∀ y, (μ y : ℂ) = rowHKernel a C f (packedRow n) y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℂ, (∀ i, w i ∈ closedBall 0 ε) →
      vandermondeFactor w * generatingTransform a μ w =
        vandermondeFactor w * (∏ i, f (w i)) := by
  obtain ⟨D,ε,r,hε,hD,hU,hr,hr1,hRatio⟩ := exists_newtonContour_near_zero a R hR
  refine ⟨ε,hε,fun w hw => ?_⟩
  rw [← alternantTransform_eq_vandermonde]
  exact packed_alternant_factorization hD hf (isCompact_closedBall _ _) hU hr hr1 hRatio μ
    (fun y => (hμ y).trans (rowHKernel_contour_eq hC hD hf _ _)) w hw

/-- Equation (122), with no spectral distinctness condition, holds on the
entire closed shifted unit polydisk for the genuine packed row law. -/
theorem symbolFamily_factorization_of_cast {a : Rates} (ha : 1 ≤ a.lower)
    {R : ℝ} {C : Contour} (hR : 0 < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) {n : ℕ} (μ : W n → ℝ)
    (hμsum : Summable (fun y => ‖μ y‖))
    (hμ : ∀ y, (μ y : ℂ) = rowHKernel a C f (packedRow n) y) :
    ∀ w : Fin n → ℂ, (∀ i, w i ∈ closedBall (1 : ℂ) 1) →
      generatingTransform a μ w = ∏ i, f (w i) := by
  let S := ball (1 : ℂ) 1
  let F := generatingTransform a μ
  let G (w : Fin n → ℂ) := ∏ i, f (w i)
  have hS : S ⊆ halfPlane R := ball_subset_closedBall.trans (closedBall_one_subset_halfPlane hR)
  have hFV : SeparatelyAnalyticOn (fun w => vandermondeFactor w * F w) S := by
    intro x hx i
    exact (separatelyAnalytic_vandermondeFactor S x hx i).mul
      (generatingTransform_separatelyAnalyticOn a ha μ hμsum x hx i)
  have hGV : SeparatelyAnalyticOn (fun w => vandermondeFactor w * G w) S := by
    intro x hx i
    exact (separatelyAnalytic_vandermondeFactor S x hx i).mul
      (separatelyAnalytic_product hf hS x hx i)
  obtain ⟨ε,hε,hnear⟩ := packed_vandermonde_factorization_near_zero hR hC hf μ hμ
  let T := S ∩ ball (0 : ℂ) ε
  have hTo : IsOpen T := isOpen_ball.inter isOpen_ball
  have hTne : T.Nonempty := by
    let d := min (ε/2) (1/2 : ℝ)
    have hd : 0 < d := lt_min (by positivity) (by norm_num)
    have hdε : d < ε := (min_le_left _ _).trans_lt (by linarith)
    have hd1 : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨(d : ℂ),?_,?_⟩
    · change dist (d : ℂ) 1 < 1
      rw [← Complex.ofReal_one, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
      change |d-1| < 1
      rw [abs_of_neg (by linarith)]
      linarith
    · change dist (d : ℂ) 0 < ε
      simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_pos hd] using hdε
  have hall : ∀ w : Fin n → ℂ, (∀ i, w i ∈ S) →
      vandermondeFactor w * F w = vandermondeFactor w * G w :=
    eqOn_pi_of_open hFV hGV (convex_ball (1 : ℂ) 1).isPreconnected
      (fun _ h => h.1) hTo hTne (fun w hw => hnear w (fun i => ball_subset_closedBall (hw i).2))
  have hFc : ContinuousOn F {w : Fin n → ℂ | ∀ i, w i ∈ closedBall (1 : ℂ) 1} :=
    generatingTransform_continuousOn a ha μ hμsum
  have hGc : ContinuousOn G {w : Fin n → ℂ | ∀ i, w i ∈ closedBall (1 : ℂ) 1} := by
    apply continuousOn_finsetProd
    intro i _
    exact (hf.continuousOn.comp (continuous_apply i).continuousOn
      (fun w hw => closedBall_one_subset_halfPlane hR (hw i)))
  exact eqOn_closedPolydisk_of_vandermonde_mul_eq (1 : ℂ) zero_lt_one hFc hGc hall

/-- Factorization of the actual infinite-factor family from (21). -/
theorem symbolFamily_factorization (a : Rates) (ha : 1 ≤ a.lower) (ω : GraphParameters a)
    {R : ℝ} {C : Contour} (hR : a.spread < R) (hβR : ω.beta 0 * R < 1)
    (hC : RateContour a R C) (n : ℕ) (w : Fin (n + 1) → ℂ)
    (hw : ∀ i, w i ∈ closedBall (1 : ℂ) 1) :
    generatingTransform a (symbolFamily a C ω.symbol n) w = ∏ i, ω.symbol (w i) := by
  apply symbolFamily_factorization_of_cast ha (a.spread_nonneg.trans_lt hR) hC
    (ω.differentiableOn_symbol hR hβR) (symbolFamily a C ω.symbol n) _
    (ω.symbolFamily_cast hR hβR hC n) w hw
  have hp := (ω.symbolFamily_coherent hR hβR hC).1 n
  simpa only [Real.norm_of_nonneg (hp.1 _)] using hp.2.1

/-- The factorized characteristic family in torus-prefix coordinates. -/
theorem torusFamily_factorization (a : Rates) (ha : 1 ≤ a.lower) (ω : GraphParameters a)
    {R : ℝ} {C : Contour} (hR : a.spread < R) (hβR : ω.beta 0 * R < 1)
    (hC : RateContour a R C) (n : ℕ) (z : Prefix Circle n) :
    torusFamily a (symbolFamily a C ω.symbol) n z =
      ∏ i : Finset.Iic n, ω.symbol (1 - (z i : ℂ)) := by
  rw [torusFamily, symbolFamily_factorization a ha ω hR hβR hC]
  · exact Equiv.prod_comp (prefixIndex n) (fun i => ω.symbol (1-(z i : ℂ)))
  · intro i
    apply mem_closedBall_iff_norm.mpr
    simpa only [sub_sub_cancel_left, norm_neg, torusCoordinates, Circle.norm_coe] using (le_refl (1 : ℝ))

/-- The rank-one product condition required by the checked exchangeable
product extremality theorem. -/
theorem torusFamily_factorization_rankOne (a : Rates) (ha : 1 ≤ a.lower) (ω : GraphParameters a)
    {R : ℝ} {C : Contour} (hR : a.spread < R) (hβR : ω.beta 0 * R < 1)
    (hC : RateContour a R C) (n : ℕ) (z : Prefix Circle n) :
    torusFamily a (symbolFamily a C ω.symbol) n z =
      ∏ i, mixture (torusBasis a ha) 0
        (countingPMF (symbolFamily a C ω.symbol 0) ((ω.symbolFamily_coherent hR hβR hC).1 0))
          (fun _ => z i) := by
  rw [torusFamily_factorization a ha ω hR hβR hC]
  apply Finset.prod_congr rfl
  intro i _
  rw [mixture_eq_torusFamily a ha _ (ω.symbolFamily_coherent hR hβR hC).1 0,
    torusFamily_factorization a ha ω hR hβR hC]
  rw [Finset.prod_eq_single (⟨0,by simp⟩ : Finset.Iic (0 : ℕ))]
  · intro j _ hj
    exact (hj (Subsingleton.elim _ _)).elim
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

/-- The image under (121) of the actual family is extreme. Recovering the
original row masses from this image is a separate application. -/
theorem torusFamily_extreme (a : Rates) (ha : 1 ≤ a.lower) (ω : GraphParameters a)
    {R : ℝ} {C : Contour} (hR : a.spread < R) (hβR : ω.beta 0 * R < 1)
    (hC : RateContour a R C) :
    torusFamily a (symbolFamily a C ω.symbol) ∈ (coherentFamily (torusBasis a ha)).extremePoints ℝ := by
  apply proposition112 (torusBasis a ha)
    (torusFamily_mem a ha (ω.symbolFamily_coherent hR hβR hC))
    (countingPMF (symbolFamily a C ω.symbol 0) ((ω.symbolFamily_coherent hR hβR hC).1 0))
  exact torusFamily_factorization_rankOne a ha ω hR hβR hC

end InhomogeneousModels.GraphDuality
