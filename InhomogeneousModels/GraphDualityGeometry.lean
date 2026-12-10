module

public import InhomogeneousModels.GraphDualityNormal

                                                                         
                                                                               
@[expose] public section

open Set Metric
noncomputable section

namespace InhomogeneousModels.GraphDuality

private theorem dist_real (b c : ℝ) : dist (b : ℂ) (c : ℂ) = |b - c| := by
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- A nested pair of rate contours with an evaluation disk containing
zero and the full trace of the inner contour in its interior. -/
theorem exists_recovery_disk (a : Rates) (R : ℝ) (hR : a.spread < R) :
    ∃ (C D : Contour) (L r : ℝ),
      let c : ℂ := ((a.upper / 2 : ℝ) : ℂ)
      RateContour a R C ∧ RateContour a R D ∧ (0 : ℂ) ∈ ball c L ∧
      D.trace ⊆ ball c L ∧ closedBall c L ⊆ C.inside ∧
      0 ≤ r ∧ r < 1 ∧
      ∀ u ∈ closedBall c L, ∀ w ∈ C.trace, ∀ k,
        ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖ := by
  let A := a.upper
  let e := (R - a.spread) / 5
  have hA : 0 < A := (a.atSite_pos 0).trans_le (a.le_upper 0)
  have he : 0 < e := div_pos (sub_pos.mpr hR) (by norm_num)
  have heeq : 5 * e = R - a.spread := by dsimp [e]; ring
  have hSpread := a.spread_nonneg
  have houter : 0 < A + R - e := by linarith
  have hinner : 0 < A / 2 + e := by positivity
  let C := circleContour (A : ℂ) (A + R - e) houter
  let D := circleContour ((A / 2 : ℝ) : ℂ) (A / 2 + e) hinner
  let L := A / 2 + 2 * e
  let r := (A + 2 * e) / (A + 4 * e)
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
  have hzero : (0 : ℂ) ∈ ball ((A / 2 : ℝ) : ℂ) L := by
    rw [mem_ball, ← Complex.ofReal_zero, dist_real]
    simp only [zero_sub, abs_neg, abs_of_pos (show 0 < A / 2 by positivity)]
    dsimp only [L]
    linarith
  have htrace : D.trace ⊆ ball ((A / 2 : ℝ) : ℂ) L := by
    rw [circleContour_trace]
    intro w hw
    rw [mem_ball, mem_sphere] at *
    dsimp only [L]
    linarith
  have hnest : closedBall ((A / 2 : ℝ) : ℂ) L ⊆ C.inside := by
    intro u hu
    rw [circleContour_inside, mem_ball]
    have hu' : dist u ((A / 2 : ℝ) : ℂ) ≤ L := hu
    have hc : dist ((A / 2 : ℝ) : ℂ) (A : ℂ) = A / 2 := by
      rw [dist_real, abs_of_nonpos (by linarith)]
      ring
    have ht := dist_triangle u ((A / 2 : ℝ) : ℂ) (A : ℂ)
    rw [hc] at ht
    dsimp only [L] at hu'
    linarith
  have hdenpos : 0 < A + 4 * e := by positivity
  refine ⟨C,D,L,r,hC,hD,hzero,htrace,hnest,div_nonneg (by positivity) hdenpos.le,
    (div_lt_one hdenpos).mpr (by linarith), ?_⟩
  intro u hu w hw k
  have hnum : dist u (a.atSite k : ℂ) ≤ A + 2 * e := by
    have hu' : dist u ((A / 2 : ℝ) : ℂ) ≤ L := hu
    have ht := dist_triangle u ((A / 2 : ℝ) : ℂ) (a.atSite k : ℂ)
    have hc : dist ((A / 2 : ℝ) : ℂ) (a.atSite k : ℂ) ≤ A / 2 := by
      rw [dist_comm, dist_real]
      exact hhalf k
    dsimp only [L] at hu'
    linarith
  have hw' : dist w (A : ℂ) = A + R - e := by
    simpa only [C, circleContour_trace, mem_sphere] using hw
  have hden : A + 4 * e ≤ dist w (a.atSite k : ℂ) := by
    have ht := dist_triangle w (a.atSite k : ℂ) (A : ℂ)
    rw [hw', dist_real, abs_of_nonpos (sub_nonpos.mpr (a.le_upper k))] at ht
    have hlower := a.lower_le k
    dsimp only [Rates.spread] at heeq
    dsimp only [A] at *
    linarith
  rw [← dist_eq_norm, ← dist_eq_norm]
  calc
    _ ≤ A + 2 * e := hnum
    _ = r * (A + 4 * e) := by dsimp [r]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (div_nonneg (by positivity) hdenpos.le)

end InhomogeneousModels.GraphDuality
