module

public import InhomogeneousModels.ScalarGeometry

@[expose] public section
noncomputable section
open Set Metric
open scoped BigOperators
namespace InhomogeneousModels

private theorem dist_real (b c : ℝ) : dist (b : ℂ) (c : ℂ) = |b - c| := by
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- Figure 4 admits circular contours for any finite collections of nonnegative
parameters. Strict margins keep every nonzero finite pole off the two curves. -/
theorem exists_correlationContours_finset (a : Rates) (bernoulli geometric : Finset ℝ)
    (hα : ∀ α ∈ bernoulli, 0 ≤ α) (hβ : ∀ β ∈ geometric, 0 ≤ β) :
    ∃ outer inner : Contour,
      CorrelationContours a outer inner (bernoulli : Set ℝ) (geometric : Set ℝ) := by
  let A := a.upper
  let Mα := ∑ α ∈ bernoulli, α
  let Mβ := ∑ β ∈ geometric, β
  let δ := 1 / (Mβ + 1)
  let ρ := min δ (1 / (Mα + 1)) / 2
  have hA : 0 < A := (a.atSite_pos 0).trans_le (a.le_upper 0)
  have hMα : 0 ≤ Mα := Finset.sum_nonneg hα
  have hMβ : 0 ≤ Mβ := Finset.sum_nonneg hβ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hαinv : 0 < 1 / (Mα + 1) := by positivity
  have hρ : 0 < ρ := div_pos (lt_min hδ hαinv) (by norm_num)
  have hρδ : ρ < δ := by
    have hmin := min_le_left δ (1 / (Mα + 1))
    dsimp [ρ]
    linarith
  have hρα : ρ < 1 / (Mα + 1) := by
    have hmin := min_le_right δ (1 / (Mα + 1))
    dsimp [ρ]
    linarith
  have houter : 0 < A / 2 + δ := by positivity
  let outer := circleContour ((A / 2 : ℝ) : ℂ) (A / 2 + δ) houter
  let inner := circleContour 0 ρ hρ
  refine ⟨outer, inner, ?_⟩
  constructor
  · intro k
    rw [circleContour_inside, mem_ball, dist_real]
    have hhalf : |a.atSite k - A / 2| ≤ A / 2 := by
      rw [abs_le]
      constructor <;> linarith [a.atSite_pos k, a.le_upper k]
    linarith
  constructor
  · rw [circleContour_inside, mem_ball, ← Complex.ofReal_zero, dist_real]
    simp only [zero_sub, abs_neg, abs_of_pos (show 0 < A / 2 by positivity)]
    linarith
  constructor
  · rw [circleContour_inside]
    exact mem_ball_self hρ
  constructor
  · intro u hu
    simp only [inner, circleContour_trace, circleContour_inside, mem_union] at hu
    have hu' : dist u 0 ≤ ρ := by
      rcases hu with hu | hu
      · exact (mem_sphere.mp hu).le
      · exact (mem_ball.mp hu).le
    rw [circleContour_inside, mem_ball]
    have hb : dist (0 : ℂ) ((A / 2 : ℝ) : ℂ) = A / 2 := by
      rw [← Complex.ofReal_zero, dist_real, zero_sub, abs_neg,
        abs_of_pos (show 0 < A / 2 by positivity)]
    have ht := dist_triangle u (0 : ℂ) ((A / 2 : ℝ) : ℂ)
    rw [hb] at ht
    linarith
  constructor
  · intro β hβmem hβne
    have hβpos : 0 < β := lt_of_le_of_ne (hβ β hβmem) (Ne.symm hβne)
    have hβle : β ≤ Mβ := Finset.single_le_sum hβ hβmem
    have hδβ : δ < β⁻¹ := by
      simpa only [δ, one_div] using one_div_lt_one_div_of_lt hβpos (show β < Mβ + 1 by linarith)
    rw [circleContour_outside, mem_compl_iff, mem_closedBall]
    have heq : -(β : ℂ)⁻¹ = ((-β⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, dist_real, abs_of_neg (by
      have hb := inv_pos.mpr hβpos
      linarith : -β⁻¹ - A / 2 < 0)]
    exact not_le.mpr (by linarith)
  · intro α hαmem hαne
    have hαpos : 0 < α := lt_of_le_of_ne (hα α hαmem) (Ne.symm hαne)
    have hαle : α ≤ Mα := Finset.single_le_sum hα hαmem
    have hρα' : ρ < α⁻¹ := hρα.trans (by
      simpa only [one_div] using one_div_lt_one_div_of_lt hαpos (show α < Mα + 1 by linarith))
    rw [circleContour_outside, mem_compl_iff, mem_closedBall, dist_zero_right,
      ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hαpos)]
    exact not_le.mpr hρα'

/-- The set-valued form of the Figure 4 construction. -/
theorem exists_correlationContours (a : Rates) (bernoulli geometric : Set ℝ)
    (hfiniteα : bernoulli.Finite) (hfiniteβ : geometric.Finite)
    (hα : ∀ α ∈ bernoulli, 0 ≤ α) (hβ : ∀ β ∈ geometric, 0 ≤ β) :
    ∃ outer inner : Contour, CorrelationContours a outer inner bernoulli geometric := by
  simpa only [Finite.coe_toFinset] using exists_correlationContours_finset a
    hfiniteα.toFinset hfiniteβ.toFinset (by simpa using hα) (by simpa using hβ)

end InhomogeneousModels
