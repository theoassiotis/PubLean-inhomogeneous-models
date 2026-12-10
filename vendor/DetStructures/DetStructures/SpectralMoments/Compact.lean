module

public import DetStructures.SpectralMoments

/-! Explicit summable bounds on every complex ball for the weighted p-series.
The majorant is its value at a negative real spectral parameter, so all rate
factors have the same sign and no lower-bound loss is needed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.SM

def pMajorant (E : Environment) (R : ℝ) (x : ℕ) : ℝ :=
  ∏ k ∈ Finset.range x, (1 + R / E.rate k)

theorem pMajorant_nonneg (E : Environment) (R : ℝ) (hR : 0 ≤ R) (x : ℕ) :
    0 ≤ pMajorant E R x := by
  exact Finset.prod_nonneg (fun k _ => add_nonneg zero_le_one
    (div_nonneg hR (E.rate_pos k).le))

theorem p_neg_eq_majorant (E : Environment) (R : ℝ) (x : ℕ) :
    p E x (-(R : ℂ)) = (pMajorant E R x : ℂ) := by
  unfold p pMajorant
  push_cast
  apply Finset.prod_congr rfl
  intro k _
  field_simp
  ring

/-- Uniform pointwise control throughout a closed complex ball. -/
theorem p_norm_le_majorant (E : Environment) (R : ℝ) {u : ℂ} (hu : ‖u‖ ≤ R) (x : ℕ) :
    ‖p E x u‖ ≤ pMajorant E R x := by
  unfold p pMajorant
  rw [norm_prod]
  apply Finset.prod_le_prod₀ (fun k _ => norm_nonneg _)
  intro k _
  have hr := E.rate_pos k
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hsub : ‖(E.rate k : ℂ) - u‖ ≤ E.rate k + R := by
    calc
      _ ≤ ‖(E.rate k : ℂ)‖ + ‖u‖ := norm_sub_le _ _
      _ = E.rate k + ‖u‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      _ ≤ _ := by linarith
  have he : 1 + R / E.rate k = (E.rate k + R) / E.rate k := by field_simp
  rw [he]
  exact (div_le_div_iff_of_pos_right hr).mpr hsub

theorem birth_p_majorant_summable (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (l : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun x => birth E t l x * pMajorant E R x) := by
  have hs := birth_p_moment_summable E t ht l (-(R : ℂ))
  have he (x : ℕ) : ‖p E x (-(R : ℂ))‖ = pMajorant E R x := by
    rw [p_neg_eq_majorant, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pMajorant_nonneg E R hR x)]
  simpa only [he] using hs

/-- A genuine summable M-test bound, valid simultaneously on an entire ball. -/
theorem birth_p_uniform_majorant (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (l : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun x => birth E t l x * pMajorant E R x) ∧
      ∀ x (u : ℂ), ‖u‖ ≤ R →
        ‖(birth E t l x : ℂ) * p E x u‖ ≤ birth E t l x * pMajorant E R x := by
  refine ⟨birth_p_majorant_summable E t ht l R hR, ?_⟩
  intro x u hu
  have hp := (birth_countingProbability E t ht l).1 x
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (p_norm_le_majorant E R hu x) hp

end DetStructures.SM
