module

public import InhomogeneousModels.ScalarCircle
public import InhomogeneousModels.ScalarToeplitz
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Set Metric
open scoped Topology
namespace InhomogeneousModels

private theorem dist_real (b c : ℝ) : dist (b : ℂ) (c : ℂ) = |b - c| := by
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- A real-centered disk entirely to the right of the prescribed vertical line. -/
theorem circleContour_rateContour (a : Rates) (R b rad : ℝ) (hrad : 0 < rad)
    (hleft : rad < b + R) (hrates : ∀ k, |a.atSite k - b| < rad) :
    RateContour a R (circleContour (b : ℂ) rad hrad) := by
  constructor
  · intro z hz
    simp only [circleContour_trace, circleContour_inside, mem_union] at hz
    have hd : ‖z - (b : ℂ)‖ ≤ rad := by
      rcases hz with hz | hz
      · exact (mem_sphere_iff_norm.mp hz).le
      · exact (mem_ball_iff_norm.mp hz).le
    have hre := Complex.abs_re_le_norm (z - (b : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    have hneg := (neg_le_abs (z.re - b)).trans (hre.trans hd)
    change -R < z.re
    linarith
  · intro k
    rw [circleContour_inside, mem_ball, dist_real]
    exact hrates k

/-- A coefficient contour with the strict geometric bound (33) at zero.
The extra half-radius leaves all rates strictly inside even if their supremum is attained. -/
theorem exists_newtonContour_at_zero (a : Rates) (R : ℝ) (hR : 0 < R) :
    ∃ (C : Contour) (r : ℝ), RateContour a R C ∧ (0 : ℂ) ∈ C.inside ∧
      0 ≤ r ∧ r < 1 ∧ ∀ w ∈ C.trace, ∀ k,
        ‖(a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖ := by
  let A := a.upper
  let d := R / 2
  have hA : 0 < A := (a.atSite_pos 0).trans_le (a.le_upper 0)
  have hd : 0 < d := by dsimp [d]; positivity
  have hrad : 0 < A + d := add_pos hA hd
  let C := circleContour (A : ℂ) (A + d) hrad
  let r := A / (A + d)
  have hC : RateContour a R C := by
    apply circleContour_rateContour a R A (A + d) hrad
    · dsimp [d]; linarith
    · intro k
      rw [abs_of_nonpos (sub_nonpos.mpr (a.le_upper k))]
      linarith [a.atSite_pos k]
  have hzero : (0 : ℂ) ∈ C.inside := by
    rw [circleContour_inside, mem_ball]
    rw [← Complex.ofReal_zero, dist_real]
    simp only [zero_sub, abs_neg, abs_of_pos hA]
    linarith
  refine ⟨C, r, hC, hzero, div_nonneg hA.le hrad.le,
    (div_lt_one hrad).mpr (by linarith), ?_⟩
  intro w hw k
  have hrateA : a.atSite k ≤ A := a.le_upper k
  have hratepos : 0 < a.atSite k := a.atSite_pos k
  have hw' : dist w (A : ℂ) = A + d := by
    simpa only [C, circleContour_trace, mem_sphere] using hw
  have hdist : a.atSite k + d ≤ dist w (a.atSite k : ℂ) := by
    have ht := dist_triangle w (a.atSite k : ℂ) (A : ℂ)
    rw [hw', dist_real, abs_of_nonpos (sub_nonpos.mpr hrateA)] at ht
    linarith
  have hbound : a.atSite k ≤ r * (a.atSite k + d) := by
    dsimp [r]
    rw [div_mul_eq_mul_div, le_div_iff₀ hrad]
    nlinarith
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hratepos, ← dist_eq_norm]
  exact hbound.trans (mul_le_mul_of_nonneg_left hdist (div_nonneg hA.le hrad.le))

/-- A uniform version of the zero-point construction on a genuine neighborhood
of zero; this is the contour geometry needed to differentiate the eigenfunction identity. -/
theorem exists_newtonContour_near_zero (a : Rates) (R : ℝ) (hR : 0 < R) :
    ∃ (C : Contour) (ε r : ℝ), 0 < ε ∧ RateContour a R C ∧
      closedBall (0 : ℂ) ε ⊆ C.inside ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ u ∈ closedBall (0 : ℂ) ε, ∀ w ∈ C.trace, ∀ k,
        ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖ := by
  let A := a.upper
  let d := R / 2
  let ε := d / 2
  have hA : 0 < A := (a.atSite_pos 0).trans_le (a.le_upper 0)
  have hd : 0 < d := by dsimp [d]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεδ : ε < d := by dsimp [ε]; linarith
  have hrad : 0 < A + d := by positivity
  let C := circleContour (A : ℂ) (A + d) hrad
  let r := (A + ε) / (A + d)
  have hC : RateContour a R C := by
    apply circleContour_rateContour a R A (A + d) hrad
    · dsimp [d]; linarith
    · intro k
      rw [abs_of_nonpos (sub_nonpos.mpr (a.le_upper k))]
      linarith [a.atSite_pos k]
  have hU : closedBall (0 : ℂ) ε ⊆ C.inside := by
    intro u hu
    rw [circleContour_inside, mem_ball]
    have hu' : dist u 0 ≤ ε := hu
    have hc : dist (0 : ℂ) (A : ℂ) = A := by
      rw [← Complex.ofReal_zero, dist_real, zero_sub, abs_neg, abs_of_pos hA]
    have ht := dist_triangle u (0 : ℂ) (A : ℂ)
    rw [hc] at ht
    linarith
  have hr : 0 ≤ r := div_nonneg (by positivity) hrad.le
  refine ⟨C, ε, r, hε, hC, hU, hr, (div_lt_one hrad).mpr (by linarith), ?_⟩
  intro u hu w hw k
  have hapos := a.atSite_pos k
  have haA : a.atSite k ≤ A := a.le_upper k
  have hnum : dist u (a.atSite k : ℂ) ≤ a.atSite k + ε := by
    have ht := dist_triangle u (0 : ℂ) (a.atSite k : ℂ)
    have hc : dist (0 : ℂ) (a.atSite k : ℂ) = a.atSite k := by
      rw [← Complex.ofReal_zero, dist_real, zero_sub, abs_neg, abs_of_pos hapos]
    rw [hc] at ht
    have hu' : dist u 0 ≤ ε := hu
    linarith
  have hden : a.atSite k + d ≤ dist w (a.atSite k : ℂ) := by
    have hw' : dist w (A : ℂ) = A + d := by
      simpa only [C, circleContour_trace, mem_sphere] using hw
    have ht := dist_triangle w (a.atSite k : ℂ) (A : ℂ)
    rw [hw', dist_real, abs_of_nonpos (sub_nonpos.mpr haA)] at ht
    linarith
  have hratio : a.atSite k + ε ≤ r * (a.atSite k + d) := by
    dsimp [r]
    rw [div_mul_eq_mul_div, le_div_iff₀ hrad]
    nlinarith
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact hnum.trans (hratio.trans (mul_le_mul_of_nonneg_left hden hr))

/-- Arbitrarily small zero-point ratios are obtained by taking a large circle,
as in the entire-symbol part of Proposition 3.8. -/
theorem exists_newtonContour_small_ratio (a : Rates) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (R : ℝ) (C : Contour), 0 < R ∧ RateContour a R C ∧
      ∀ w ∈ C.trace, ∀ k,
        ‖(a.atSite k : ℂ)‖ ≤ δ * ‖w - (a.atSite k : ℂ)‖ := by
  let A := a.upper
  let d := A / δ
  have hA : 0 < A := (a.atSite_pos 0).trans_le (a.le_upper 0)
  have hd : 0 < d := div_pos hA hδ
  have hrad : 0 < A + d := by positivity
  let C := circleContour (A : ℂ) (A + d) hrad
  have hC : RateContour a (2 * d) C := by
    apply circleContour_rateContour a (2 * d) A (A + d) hrad
    · linarith
    · intro k
      rw [abs_of_nonpos (sub_nonpos.mpr (a.le_upper k))]
      linarith [a.atSite_pos k]
  refine ⟨2 * d, C, by positivity, hC, ?_⟩
  intro w hw k
  have hapos := a.atSite_pos k
  have haA : a.atSite k ≤ A := a.le_upper k
  have hden : a.atSite k + d ≤ dist w (a.atSite k : ℂ) := by
    have hw' : dist w (A : ℂ) = A + d := by
      simpa only [C, circleContour_trace, mem_sphere] using hw
    have ht := dist_triangle w (a.atSite k : ℂ) (A : ℂ)
    rw [hw', dist_real, abs_of_nonpos (sub_nonpos.mpr haA)] at ht
    linarith
  have hdeq : δ * d = A := by dsimp [d]; field_simp
  have hsmall : a.atSite k ≤ δ * (a.atSite k + d) := by
    have hh := mul_pos hδ hapos
    nlinarith
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hapos, ← dist_eq_norm]
  exact hsmall.trans (mul_le_mul_of_nonneg_left hden hδ.le)

/-- The rectangle `U_ε` in equation (35). -/
def newtonRectangle (a : Rates) (ε : ℝ) : Set ℂ :=
  {z | -ε ≤ z.re ∧ z.re ≤ a.upper ∧ -ε ≤ z.im ∧ z.im ≤ ε}

theorem isClosed_newtonRectangle (a : Rates) (ε : ℝ) : IsClosed (newtonRectangle a ε) :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)))

/-- The nested contours in (33)--(35), with a compact disk on which the ratio
bound holds uniformly. The outer right endpoint is enlarged slightly so that
an attained largest rate is strictly enclosed, as required by the contour definition. -/
theorem exists_nested_rateContours_rectangle (a : Rates) (R : ℝ) (hR : a.spread < R) :
    ∃ (C D : Contour) (U : Set ℂ) (r : ℝ),
      RateContour a R C ∧ RateContour a R D ∧ IsCompact U ∧ D.trace ⊆ U ∧
      (0 : ℂ) ∈ D.inside ∧ (0 : ℂ) ∈ U ∧ U ⊆ C.inside ∧
      (∃ ε : ℝ, 0 < ε ∧ newtonRectangle a ε ⊆ U) ∧
      0 ≤ r ∧ r < 1 ∧ ∀ u ∈ U, ∀ w ∈ C.trace, ∀ k,
        ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖ := by
  let A := a.upper
  let e := (R - a.spread) / 4
  have hA : 0 < A := (a.atSite_pos 0).trans_le (a.le_upper 0)
  have he : 0 < e := div_pos (sub_pos.mpr hR) (by norm_num)
  have heeq : 4 * e = R - a.spread := by dsimp [e]; ring
  have hspread : 0 ≤ a.spread := a.spread_nonneg
  have heR : 2 * e < R := by linarith
  have houter : 0 < A + R - e := by linarith
  have hinner : 0 < A / 2 + e := by positivity
  let C := circleContour (A : ℂ) (A + R - e) houter
  let D := circleContour ((A / 2 : ℝ) : ℂ) (A / 2 + e) hinner
  let U := closedBall ((A / 2 : ℝ) : ℂ) (A / 2 + e)
  let r := (A + e) / (A + 3 * e)
  have hhalf (k : ℕ) : |a.atSite k - A / 2| ≤ A / 2 := by
    rw [abs_le]
    constructor <;> linarith [a.atSite_pos k, a.le_upper k]
  have hC : RateContour a R C := by
    apply circleContour_rateContour a R A (A + R - e) houter
    · linarith
    · intro k
      rw [abs_of_nonpos (sub_nonpos.mpr (a.le_upper k))]
      linarith [a.atSite_pos k]
  have hD : RateContour a R D := by
    apply circleContour_rateContour a R (A / 2) (A / 2 + e) hinner
    · linarith
    · intro k
      exact (hhalf k).trans_lt (by linarith)
  have hzeroD : (0 : ℂ) ∈ D.inside := by
    rw [circleContour_inside, mem_ball, ← Complex.ofReal_zero, dist_real]
    simp only [zero_sub, abs_neg, abs_of_pos (show 0 < A / 2 by positivity)]
    linarith
  have hzeroU : (0 : ℂ) ∈ U := by
    exact ball_subset_closedBall (by simpa only [D, circleContour_inside] using hzeroD)
  have htrace : D.trace ⊆ U := by
    rw [circleContour_trace]
    exact sphere_subset_closedBall
  have hnest : U ⊆ C.inside := by
    intro u hu
    rw [circleContour_inside, mem_ball]
    have hu' : dist u ((A / 2 : ℝ) : ℂ) ≤ A / 2 + e := hu
    have hc : dist ((A / 2 : ℝ) : ℂ) (A : ℂ) = A / 2 := by
      rw [dist_real, abs_of_nonpos (by linarith)]
      ring
    have ht := dist_triangle u ((A / 2 : ℝ) : ℂ) (A : ℂ)
    rw [hc] at ht
    linarith
  have hdenpos : 0 < A + 3 * e := by positivity
  have hrnonneg : 0 ≤ r := div_nonneg (by positivity) hdenpos.le
  have hrlt : r < 1 := (div_lt_one hdenpos).mpr (by linarith)
  refine ⟨C, D, U, r, hC, hD, isCompact_closedBall _ _, htrace, hzeroD, hzeroU,
    hnest, ?_, hrnonneg, hrlt, ?_⟩
  · refine ⟨e / 3, by positivity, ?_⟩
    intro u hu
    change dist u ((A / 2 : ℝ) : ℂ) ≤ A / 2 + e
    rw [dist_eq_norm]
    have hu' : -e / 3 ≤ u.re ∧ u.re ≤ A ∧ -e / 3 ≤ u.im ∧ u.im ≤ e / 3 := by
      simpa only [newtonRectangle, mem_ofPred_eq, neg_div] using hu
    have hre : |u.re - A / 2| ≤ A / 2 + e / 3 := by
      rw [abs_le]
      constructor <;> linarith [hu'.1, hu'.2.1]
    have him : |u.im| ≤ e / 3 := abs_le.mpr ⟨by linarith [hu'.2.2.1], hu'.2.2.2⟩
    have hn := Complex.norm_le_abs_re_add_abs_im (u - ((A / 2 : ℝ) : ℂ))
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hn
    linarith
  · intro u hu w hw k
    have hnum : dist u (a.atSite k : ℂ) ≤ A + e := by
      have hu' : dist u ((A / 2 : ℝ) : ℂ) ≤ A / 2 + e := hu
      have ht := dist_triangle u ((A / 2 : ℝ) : ℂ) (a.atSite k : ℂ)
      have hc : dist ((A / 2 : ℝ) : ℂ) (a.atSite k : ℂ) ≤ A / 2 := by
        rw [dist_comm, dist_real]
        exact hhalf k
      linarith
    have hw' : dist w (A : ℂ) = A + R - e := by
      simpa only [C, circleContour_trace, mem_sphere] using hw
    have hden : A + 3 * e ≤ dist w (a.atSite k : ℂ) := by
      have ht := dist_triangle w (a.atSite k : ℂ) (A : ℂ)
      rw [hw', dist_real, abs_of_nonpos (sub_nonpos.mpr (a.le_upper k))] at ht
      have hlower := a.lower_le k
      dsimp only [Rates.spread] at heeq
      dsimp only [A] at *
      linarith
    rw [← dist_eq_norm, ← dist_eq_norm]
    calc
      dist u (a.atSite k : ℂ) ≤ A + e := hnum
      _ = r * (A + 3 * e) := by dsimp [r]; field_simp
      _ ≤ r * dist w (a.atSite k : ℂ) := mul_le_mul_of_nonneg_left hden hrnonneg

/-- The basic nested-contour API, retaining only the compact evaluation disk. -/
theorem exists_nested_rateContours (a : Rates) (R : ℝ) (hR : a.spread < R) :
    ∃ (C D : Contour) (U : Set ℂ) (r : ℝ),
      RateContour a R C ∧ RateContour a R D ∧ IsCompact U ∧ D.trace ⊆ U ∧
      (0 : ℂ) ∈ D.inside ∧ (0 : ℂ) ∈ U ∧ U ⊆ C.inside ∧
      0 ≤ r ∧ r < 1 ∧ ∀ u ∈ U, ∀ w ∈ C.trace, ∀ k,
        ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖ := by
  obtain ⟨C, D, U, r, hC, hD, hUc, htrace, hzeroD, hzeroU, hU, _, hr, hr', hdist⟩ :=
    exists_nested_rateContours_rectangle a R hR
  exact ⟨C, D, U, r, hC, hD, hUc, htrace, hzeroD, hzeroU, hU, hr, hr', hdist⟩

end InhomogeneousModels
