module

public import InhomogeneousModels.ScalarGeometry
public import InhomogeneousModels.ScalarNewtonSeries
public import InhomogeneousModels.ScalarNewton
public import Mathlib.Data.Nat.Dist

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace InhomogeneousModels

/-- Finite truncations of the eigenfunction sum in (42). -/
def eigenPartial (a : Rates) (C : Contour) (f : ℂ → ℂ) (x n : ℕ) (u : ℂ) : ℂ :=
  ∑ y ∈ Finset.range n, toeplitz a C f x y * p a y u

private theorem eigenPartial_eq_newton (a : Rates) (C : Contour) (f : ℂ → ℂ)
    (x n : ℕ) (u : ℂ) :
    eigenPartial a C f x n u = newtonPartial a C (fun z => p a x z * f z) n u := by
  unfold eigenPartial newtonPartial
  apply Finset.sum_congr rfl
  intro y hy
  rw [toeplitz_mul_p_left, mul_comm]

/-- Lemma 3.7 on any compact evaluation set satisfying the paper's ratio bound.
The proof is precisely Newton expansion of `p_x f`, as in the source. -/
theorem lemma37_on_compact {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R))
    {U : Set ℂ} (hUc : IsCompact U) (hU : U ⊆ C.inside) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1)
    (hdist : ∀ u ∈ U, ∀ w ∈ C.trace, ∀ k,
      ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖) (x : ℕ) :
    TendstoUniformlyOn (eigenPartial a C f x) (fun u => f u * p a x u) atTop U ∧
      ∀ u ∈ U, Summable (fun y => ‖toeplitz a C f x y * p a y u‖) ∧
        HasSum (fun y => toeplitz a C f x y * p a y u) (f u * p a x u) := by
  have hpf : DifferentiableOn ℂ (fun z => p a x z * f z) (halfPlane R) :=
    (differentiable_p a x).differentiableOn.mul hf
  have h := newton_series hC hpf hUc hU hr hr' hdist
  have heq : newtonPartial a C (fun z => p a x z * f z) = eigenPartial a C f x := by
    funext n u
    exact (eigenPartial_eq_newton a C f x n u).symm
  constructor
  · have huni := h.1
    rw [heq] at huni
    convert huni using 1
    funext u
    ring
  · intro u hu
    have hh := h.2 u hu
    simp_rw [toeplitz_mul_p_left] at hh
    simpa only [mul_comm] using hh

/-- Equation (42), with the sum interpreted by the proved convergent series. -/
theorem lemma37 {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R))
    {U : Set ℂ} (hUc : IsCompact U) (hU : U ⊆ C.inside) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1)
    (hdist : ∀ u ∈ U, ∀ w ∈ C.trace, ∀ k,
      ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖)
    (x : ℕ) {u : ℂ} (hu : u ∈ U) :
    (∑' y : ℕ, toeplitz a C f x y * p a y u) = f u * p a x u :=
  ((lemma37_on_compact hC hf hUc hU hr hr' hdist x).2 u hu).2.tsum_eq

theorem RateContour.mono {a : Rates} {R S : ℝ} {C : Contour}
    (hC : RateContour a R C) (hRS : R ≤ S) : RateContour a S C := by
  refine ⟨?_, hC.2⟩
  intro z hz
  have hh := hC.1 hz
  change -S < z.re
  change -R < z.re at hh
  linarith

/-- The eigenfunction identity holds uniformly on a closed neighborhood of zero,
for the original coefficient contour, so the identity is available for local differentiation. -/
theorem lemma37_near_zero {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (x : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧
      TendstoUniformlyOn (eigenPartial a C f x) (fun u => f u * p a x u)
        atTop (Metric.closedBall 0 ε) ∧
      ∀ u ∈ Metric.closedBall (0 : ℂ) ε,
        Summable (fun y => ‖toeplitz a C f x y * p a y u‖) ∧
          HasSum (fun y => toeplitz a C f x y * p a y u) (f u * p a x u) := by
  obtain ⟨D, ε, r, hε, hD, hU, hr, hr', hdist⟩ := exists_newtonContour_near_zero a R hR
  have h := lemma37_on_compact hD hf (isCompact_closedBall _ _) hU hr hr' hdist x
  have hCD : toeplitz a C f = toeplitz a D f := by
    funext x y
    exact toeplitz_contour_eq hC hD hf x y
  have heq : eigenPartial a C f x = eigenPartial a D f x := by
    funext n u
    unfold eigenPartial
    simp_rw [hCD]
  rw [heq]
  simp_rw [hCD]
  exact ⟨ε, hε, h⟩

/-- Lemma 3.3 on the explicit rectangle (35), including its uniform and
absolute convergence assertions, with the coefficients of the original contour. -/
theorem lemma33_rectangle {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) :
    ∃ ε : ℝ, 0 < ε ∧ TendstoUniformlyOn (newtonPartial a C f) f atTop (newtonRectangle a ε) ∧
      ∀ u ∈ newtonRectangle a ε,
        Summable (fun y => ‖p a y u * toeplitz a C f 0 y‖) ∧
          HasSum (fun y => p a y u * toeplitz a C f 0 y) (f u) := by
  obtain ⟨D, E, U, r, hD, hE, hUc, htrace, hzeroE, hzeroU, hU,
    ⟨ε, hε, hrect⟩, hr, hr', hdist⟩ := exists_nested_rateContours_rectangle a R hR
  have hrectc : IsCompact (newtonRectangle a ε) :=
    hUc.of_isClosed_subset (isClosed_newtonRectangle a ε) hrect
  have h := newton_series hD hf hrectc (hrect.trans hU) hr hr'
    (fun u hu w hw k => hdist u (hrect hu) w hw k)
  have hCD : toeplitz a C f = toeplitz a D f := by
    funext x y
    exact toeplitz_contour_eq hC hD hf x y
  have heq : newtonPartial a C f = newtonPartial a D f := by
    funext n u
    unfold newtonPartial
    simp_rw [hCD]
  rw [heq]
  simp_rw [hCD]
  exact ⟨ε, hε, h⟩

/-- Lemma 3.7 on the paper's rectangle (35), following Lemma 3.3 applied to `p_x f`. -/
theorem lemma37_rectangle {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (x : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧
      TendstoUniformlyOn (eigenPartial a C f x) (fun u => f u * p a x u)
        atTop (newtonRectangle a ε) ∧
      ∀ u ∈ newtonRectangle a ε,
        Summable (fun y => ‖toeplitz a C f x y * p a y u‖) ∧
          HasSum (fun y => toeplitz a C f x y * p a y u) (f u * p a x u) := by
  obtain ⟨D, E, U, r, hD, hE, hUc, htrace, hzeroE, hzeroU, hU,
    ⟨ε, hε, hrect⟩, hr, hr', hdist⟩ := exists_nested_rateContours_rectangle a R hR
  have hrectc : IsCompact (newtonRectangle a ε) :=
    hUc.of_isClosed_subset (isClosed_newtonRectangle a ε) hrect
  have h := lemma37_on_compact hD hf hrectc (hrect.trans hU) hr hr'
    (fun u hu w hw k => hdist u (hrect hu) w hw k) x
  have hCD : toeplitz a C f = toeplitz a D f := by
    funext x y
    exact toeplitz_contour_eq hC hD hf x y
  have heq : eigenPartial a C f x = eigenPartial a D f x := by
    funext n u
    unfold eigenPartial
    simp_rw [hCD]
  rw [heq]
  simp_rw [hCD]
  exact ⟨ε, hε, h⟩

/-- A factor-by-factor version of the decay estimate, starting at any spatial index. -/
theorem norm_p_div_le_pow_gap (a : Rates) {w : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hdist : ∀ k, ‖(a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖)
    (hw : ∀ k, w ≠ (a.atSite k : ℂ)) (x n : ℕ) :
    ‖p a x w / p a (x + n) w‖ ≤ r ^ n := by
  have hp (k : ℕ) : p a k w ≠ 0 := p_ne_zero_of_ne_rates a k (fun i _ => hw i)
  have hfactor (k : ℕ) : ‖(1 - w / (a.atSite k : ℂ))⁻¹‖ ≤ r := by
    have heq : (1 - w / (a.atSite k : ℂ))⁻¹ =
        -(a.atSite k : ℂ) / (w - (a.atSite k : ℂ)) := by
      have hlinear : 1 - w / (a.atSite k : ℂ) =
          -(w - (a.atSite k : ℂ)) / (a.atSite k : ℂ) := by
        field_simp [a.atSite_ne_zero k]
        ring
      rw [hlinear, inv_div, div_neg, neg_div]
    rw [heq, norm_div, norm_neg]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hw k)))).mpr (hdist k)
  induction n with
  | zero => simp [hp]
  | succ n ih =>
    rw [show x + (n + 1) = (x + n) + 1 by omega, p_succ]
    have heq : p a x w / (p a (x + n) w * (1 - w / (a.atSite (x + n) : ℂ))) =
        (p a x w / p a (x + n) w) * (1 - w / (a.atSite (x + n) : ℂ))⁻¹ := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [heq, norm_mul, pow_succ]
    exact mul_le_mul ih (hfactor (x + n)) (norm_nonneg _) (pow_nonneg hr n)

/-- The contour proof of uniform spatial decay: each intervening rate factor
contributes at most `r`, and the contour length and symbol bound are independent of x,y. -/
theorem toeplitz_decay_of_ratio {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R))
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hdist : ∀ w ∈ C.trace, ∀ k,
      ‖(a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, ‖toeplitz a C f x y‖ ≤ K * r ^ Nat.dist x y := by
  obtain ⟨B, hB⟩ := C.isCompact_trace.exists_bound_of_continuousOn
    (hf.continuousOn.mono (fun _ hz => hC.1 (Or.inl hz)))
  let M := max B 0
  let L := (∫ t in 0..1, ‖deriv C.curve t‖) / ‖twoPiI‖
  have hM : 0 ≤ M := le_max_right _ _
  have hL : 0 ≤ L := div_nonneg
    (intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => norm_nonneg _))
    (norm_nonneg _)
  have hlower : 0 < a.lower := a.lowerPositive
  let K := a.lower⁻¹ * L * M
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (inv_nonneg.mpr hlower.le) hL) hM
  refine ⟨K, hK, ?_⟩
  intro x y
  by_cases hxy : x ≤ y
  · have hpref : ‖-(a.atSite y : ℂ)⁻¹‖ ≤ a.lower⁻¹ := by
      rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (a.atSite_pos y)]
      simpa only [one_div] using one_div_le_one_div_of_le hlower (a.lower_le y)
    have hbound : ‖C.integral (fun w => p a x w / p a (y + 1) w * f w)‖ ≤
        L * (M * r ^ Nat.dist x y) := by
      apply C.norm_integral_le
      intro w hw
      have hq := norm_p_div_le_pow_gap a hr (hdist w hw)
        (fun k he => (hC.2 k).1 (he ▸ hw)) x (y + 1 - x)
      rw [show x + (y + 1 - x) = y + 1 by omega] at hq
      have hpow : r ^ (y + 1 - x) ≤ r ^ Nat.dist x y := by
        rw [Nat.dist_eq_sub_of_le hxy, show y + 1 - x = (y - x) + 1 by omega, pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hr _) hr'.le
      rw [norm_mul]
      calc
        _ ≤ r ^ Nat.dist x y * M :=
          mul_le_mul (hq.trans hpow) ((hB w hw).trans (le_max_left _ _))
            (norm_nonneg _) (pow_nonneg hr _)
        _ = _ := mul_comm _ _
    rw [toeplitz, norm_mul]
    calc
      _ ≤ a.lower⁻¹ * (L * (M * r ^ Nat.dist x y)) :=
        mul_le_mul hpref hbound (norm_nonneg _) (inv_nonneg.mpr hlower.le)
      _ = K * r ^ Nat.dist x y := by dsimp [K]; ring
  · rw [toeplitz_eq_zero_of_lt hC hf (by omega), norm_zero]
    exact mul_nonneg hK (pow_nonneg hr _)

                                                                          
theorem proposition38 {a : Rates} {R : ℝ} {C : Contour} (hR : 0 < R)
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R)) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ x y, ‖toeplitz a C f x y‖ ≤ K * r ^ Nat.dist x y := by
  obtain ⟨D, r, hD, hzero, hr, hr', hdist⟩ := exists_newtonContour_at_zero a R hR
  obtain ⟨K, hK, hbound⟩ := toeplitz_decay_of_ratio hD hf hr hr' hdist
  refine ⟨r, hr, hr', K, hK, ?_⟩
  intro x y
  rw [toeplitz_contour_eq hC hD hf]
  exact hbound x y

/-- The decay ratio in Proposition 3.8 can be chosen strictly positive. -/
theorem proposition38_positive {a : Rates} {R : ℝ} {C : Contour} (hR : 0 < R)
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ x y, ‖toeplitz a C f x y‖ ≤ K * r ^ Nat.dist x y := by
  obtain ⟨r, hr, hr', K, hK, hbound⟩ := proposition38 hR hC hf
  let s := max r (1 / 2)
  refine ⟨s, lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt hr' (by norm_num), K, hK, ?_⟩
  intro x y
  exact (hbound x y).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr (le_max_left _ _) _) hK)

/-- The fixed-row form of Proposition 3.8 used when summing minors against
polynomially growing weights. -/
theorem proposition38_row_decay {a : Rates} {R : ℝ} {C : Contour} (hR : 0 < R)
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x, ∃ A : ℝ, 0 ≤ A ∧
      ∀ y, ‖toeplitz a C f x y‖ ≤ A * r ^ y := by
  obtain ⟨r, hr, hr', K, hK, hbound⟩ := proposition38_positive hR hC hf
  refine ⟨r, hr, hr', ?_⟩
  intro x
  refine ⟨K / r ^ x, div_nonneg hK (pow_nonneg hr.le _), ?_⟩
  intro y
  by_cases hxy : x ≤ y
  · calc
      _ ≤ K * r ^ Nat.dist x y := hbound x y
      _ = (K / r ^ x) * r ^ y := by
        rw [Nat.dist_eq_sub_of_le hxy]
        have hy : y = (y - x) + x := by omega
        conv_rhs => rw [hy, pow_add]
        field_simp
  · rw [toeplitz_eq_zero_of_lt hC hf (by omega), norm_zero]
    exact mul_nonneg (div_nonneg hK (pow_nonneg hr.le _)) (pow_nonneg hr.le _)

/-- Contour deformation for entire symbols when the two circles use different half-planes. -/
theorem toeplitz_contour_eq_entire {a : Rates} {R S : ℝ} {C D : Contour}
    (hC : RateContour a R C) (hD : RateContour a S D) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (x y : ℕ) : toeplitz a C f x y = toeplitz a D f x y :=
  toeplitz_contour_eq (hC.mono (le_max_left R S)) (hD.mono (le_max_right R S))
    hf.differentiableOn x y

/-- The entire-symbol clause of Lemma 3.7, at every complex spectral parameter. -/
theorem lemma37_entire {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (x : ℕ) (u : ℂ) :
    Summable (fun y => ‖toeplitz a C f x y * p a y u‖) ∧
      HasSum (fun y => toeplitz a C f x y * p a y u) (f u * p a x u) := by
  have hlower : 0 < a.lower := a.lowerPositive
  let M := 1 + ‖u‖ / a.lower
  let δ := 1 / (2 * M)
  have hM : 0 < M := by dsimp [M]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨S, D, hS, hD, hdist0⟩ := exists_newtonContour_small_ratio a δ hδ
  have hdist : ∀ v ∈ ({u} : Set ℂ), ∀ w ∈ D.trace, ∀ k,
      ‖v - (a.atSite k : ℂ)‖ ≤ (1 / 2 : ℝ) * ‖w - (a.atSite k : ℂ)‖ := by
    intro v hv w hw k
    have hvu : v = u := mem_singleton_iff.mp hv
    subst v
    have hnorm : ‖u - (a.atSite k : ℂ)‖ ≤ M * ‖(a.atSite k : ℂ)‖ := by
      have hlinear : ‖u‖ ≤ ‖u‖ / a.lower * a.atSite k := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlower]
        exact mul_le_mul_of_nonneg_left (a.lower_le k) (norm_nonneg u)
      calc
        _ ≤ ‖u‖ + ‖(a.atSite k : ℂ)‖ := norm_sub_le _ _
        _ ≤ M * ‖(a.atSite k : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (a.atSite_pos k)]
          dsimp [M]
          nlinarith
    calc
      _ ≤ M * ‖(a.atSite k : ℂ)‖ := hnorm
      _ ≤ M * (δ * ‖w - (a.atSite k : ℂ)‖) :=
        mul_le_mul_of_nonneg_left (hdist0 w hw k) hM.le
      _ = _ := by dsimp [δ]; field_simp
  have hU : ({u} : Set ℂ) ⊆ D.inside := by
    intro v hv
    exact D.mem_inside_of_dist_le_mul (hD.2 0) (r := (1 / 2 : ℝ)) (by norm_num)
      (fun w hw => hdist v hv w hw 0)
  have h := (lemma37_on_compact hD hf.differentiableOn isCompact_singleton hU
    (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hdist x).2 u (mem_singleton u)
  have hCD : toeplitz a C f = toeplitz a D f := by
    funext x y
    exact toeplitz_contour_eq_entire hC hD hf x y
  simpa only [hCD] using h

/-- Proposition 3.8, the entire case: the decay ratio can be chosen arbitrarily in (0,1). -/
theorem proposition38_entire {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, ‖toeplitz a C f x y‖ ≤ K * δ ^ Nat.dist x y := by
  obtain ⟨S, D, hS, hD, hdist⟩ := exists_newtonContour_small_ratio a δ hδ
  obtain ⟨K, hK, hbound⟩ := toeplitz_decay_of_ratio hD hf.differentiableOn hδ.le hδ' hdist
  refine ⟨K, hK, ?_⟩
  intro x y
  rw [toeplitz_contour_eq_entire hC hD hf]
  exact hbound x y

/-- The elementary sequence-space consequence of a geometric kernel bound. -/
theorem summable_action_of_geometric_decay (T : ℕ → ℕ → ℂ)
    (K r G M : ℝ) (hK : 0 ≤ K) (hr : 0 ≤ r) (_hG : 0 ≤ G) (hM : 0 ≤ M)
    (hMr : M * r < 1) (hT : ∀ x y, ‖T x y‖ ≤ K * r ^ Nat.dist x y)
    (g : ℕ → ℂ) (hg : ∀ y, ‖g y‖ ≤ G * M ^ y) (x : ℕ) :
    Summable (fun y => T x y * g y) := by
  apply (summable_nat_add_iff x).1
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (mul_nonneg hr hM) (by simpa only [mul_comm] using hMr)).mul_left
      (K * G * M ^ x))
  intro n
  rw [norm_mul]
  have hdist : Nat.dist x (n + x) = n := by
    rw [Nat.dist_eq_sub_of_le (show x ≤ n + x by omega)]
    omega
  calc
    _ ≤ (K * r ^ n) * (G * M ^ (n + x)) := by
      apply mul_le_mul
      · simpa only [hdist] using hT x (n + x)
      · exact hg (n + x)
      · exact norm_nonneg _
      · exact mul_nonneg hK (pow_nonneg hr n)
    _ = K * G * M ^ x * (r * M) ^ n := by rw [pow_add, mul_pow]; ring

/-- The first sequence-space assertion of Proposition 3.8. The strict product
bound is equivalent to `M < r⁻¹` because the chosen ratio is positive. -/
theorem proposition38_action {a : Rates} {R : ℝ} {C : Contour} (hR : 0 < R)
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (halfPlane R)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ M : ℝ, 0 ≤ M → M * r < 1 →
      ∀ (g : ℕ → ℂ) (G : ℝ), 0 ≤ G → (∀ y, ‖g y‖ ≤ G * M ^ y) →
        ∀ x, Summable (fun y => toeplitz a C f x y * g y) := by
  obtain ⟨r, hr, hr', K, hK, hbound⟩ := proposition38 hR hC hf
  let s := max r (1 / 2)
  have hs : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hs' : s < 1 := max_lt hr' (by norm_num)
  refine ⟨s, hs, hs', ?_⟩
  intro M hM hMs g G hG hg x
  apply summable_action_of_geometric_decay (toeplitz a C f) K s G M hK hs.le hG hM hMs
    (fun i j => (hbound i j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr (le_max_left _ _) _) hK)) g hg x

/-- Entire symbols act on every sequence of at most exponential growth. -/
theorem proposition38_entire_action {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (g : ℕ → ℂ) (M G : ℝ) (hM : 0 < M) (hG : 0 ≤ G)
    (hg : ∀ y, ‖g y‖ ≤ G * M ^ y) (x : ℕ) :
    Summable (fun y => toeplitz a C f x y * g y) := by
  let δ := min (1 / 2) (1 / (2 * M))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hMδ : M * δ < 1 := by
    have hle : M * δ ≤ M * (1 / (2 * M)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
    have heq : M * (1 / (2 * M)) = (1 / 2 : ℝ) := by field_simp
    rw [heq] at hle
    linarith
  obtain ⟨K, hK, hbound⟩ := proposition38_entire hC hf δ hδ hδ'
  exact summable_action_of_geometric_decay (toeplitz a C f) K δ G M hK hδ.le hG hM.le
    hMδ hbound g hg x

end InhomogeneousModels
