module

public import InhomogeneousModels.LevelTiltScalar
public import InhomogeneousModels.ScalarComposition
public import InhomogeneousModels.ScalarBirthContour

@[expose] public section
open scoped BigOperators NNReal
open Set
noncomputable section
attribute [local instance] Classical.propDecidable
namespace InhomogeneousModels

theorem levelEigenfunction_ratio (kind : LevelTiltKind) (a : Rates) {γ : ℝ}
    (hγ : kind.admissible γ) {x y : ℕ} (hxy : x ≤ y) :
    levelEigenfunction kind a γ y / levelEigenfunction kind a γ x =
      ∏ k ∈ Finset.Ico x y, (1-kind.node γ/a.atSite k) := by
  apply (div_eq_iff (levelEigenfunction_pos kind a hγ x).ne').mpr
  rw [mul_comm]
  exact (Finset.prod_range_mul_prod_Ico _ hxy).symm

/-- Proposition 6.3 for one literal Bernoulli step. -/
theorem bernoulliMass_tilt (a : Rates) {γ : ℝ}
    (hγ : LevelTiltKind.bernoulli.admissible γ) (x y : ℕ) :
    bernoulliMass (tiltedRates .bernoulli a γ hγ) 1 x y =
      γ * (levelEigenfunction .bernoulli a γ y / levelEigenfunction .bernoulli a γ x) *
        bernoulliMass a 1 x y := by
  have hx : levelEigenfunction .bernoulli a γ x ≠ 0 := (levelEigenfunction_pos _ a hγ x).ne'
  have ha := (a.atSite_pos x).ne'
  have hg := hγ.1.ne'
  by_cases hy : y = x+1
  · subst y
    rw [levelEigenfunction_succ]
    simp only [bernoulliMass,ite_true,one_mul,tiltedRates_atSite,LevelTiltKind.rate,LevelTiltKind.node]
    field_simp
    ring
  · by_cases he : y = x
    · subst y
      have hn : ¬ x = x+1 := by omega
      simp only [bernoulliMass,ite_eq_right hn,ite_true,one_mul,tiltedRates_atSite,
        LevelTiltKind.rate,div_self hx]
      ring
    · simp only [bernoulliMass,ite_eq_right hy,ite_eq_right he,mul_zero]

private theorem geometric_tilt_factor (a : Rates) {γ : ℝ}
    (hγ : LevelTiltKind.geometric.admissible γ) (x : ℕ) :
    (tiltedRates .geometric a γ hγ).atSite x / (1+(tiltedRates .geometric a γ hγ).atSite x) =
      (1-LevelTiltKind.geometric.node γ/a.atSite x) * (a.atSite x/(1+a.atSite x)) := by
  have hg : γ ≠ 0 := (LevelTiltKind.rateScale_pos .geometric hγ).ne'
  have ha := (a.atSite_pos x).ne'
  have hd : 1+a.atSite x ≠ 0 := by have := a.atSite_pos x; positivity
  simp only [tiltedRates_atSite,LevelTiltKind.rate,LevelTiltKind.node]
  field_simp
  ring

/-- Proposition 6.3 for a geometric step, with no restriction on the spread
of the tilted rate field. Only the elementary geometric masses are used. -/
theorem geometricMass_tilt (a : Rates) {γ : ℝ}
    (hγ : LevelTiltKind.geometric.admissible γ) (x y : ℕ) :
    geometricMass (tiltedRates .geometric a γ hγ) 1 x y =
      γ⁻¹ * (levelEigenfunction .geometric a γ y / levelEigenfunction .geometric a γ x) *
        geometricMass a 1 x y := by
  by_cases hxy : x ≤ y
  · have ht : geometricTail (tiltedRates .geometric a γ hγ) 1 x y =
        (levelEigenfunction .geometric a γ y / levelEigenfunction .geometric a γ x) *
          geometricTail a 1 x y := by
      rw [levelEigenfunction_ratio .geometric a hγ hxy]
      unfold geometricTail
      simp only [one_mul,← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun k _ => geometric_tilt_factor a hγ k)
    simp only [geometricMass,ite_eq_left hxy,one_mul]
    rw [ht]
    have hd : 1+(tiltedRates .geometric a γ hγ).atSite y = γ*(1+a.atSite y) := by
      simp only [tiltedRates_atSite,LevelTiltKind.rate]
      ring
    rw [hd]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · simp only [geometricMass,ite_eq_right hxy,mul_zero]

/-- Finite-step Doob telescoping. This is a pointwise identity of each
convolution summand, so no unproved summation interchange is needed. -/
theorem kernelPower_doob {S : Type*} [DecidableEq S] (P Q : S → S → ℝ)
    (h : S → ℝ) (hh : ∀ x, h x ≠ 0) (c : ℝ)
    (hPQ : ∀ x y, Q x y = c * (h y/h x) * P x y) (n : ℕ) (x y : S) :
    kernelPower Q n x y = c^n * (h y/h x) * kernelPower P n x y := by
  induction n generalizing x with
  | zero =>
    simp only [kernelPower,pow_zero,one_mul]
    by_cases he : x = y
    · subst y; simp [delta,div_self (hh x)]
    · simp [delta,he]
  | succ n ih =>
    simp only [kernelPower,compose,hPQ,ih]
    have he (z : S) : (c * (h z/h x) * P x z) *
        (c^n * (h y/h z) * kernelPower P n z y) =
        (c^(n+1) * (h y/h x)) * (P x z * kernelPower P n z y) := by
      rw [pow_succ]
      field_simp [hh x,hh z]
    simp_rw [he,tsum_mul_left]

/-- Proposition 6.3 for any number of Bernoulli steps, before the contour
identification of the base powers. -/
theorem bernoulliMass_tilt_power (a : Rates) {γ : ℝ}
    (hγ : LevelTiltKind.bernoulli.admissible γ) (n x y : ℕ) :
    kernelPower (bernoulliMass (tiltedRates .bernoulli a γ hγ) 1) n x y =
      (LevelTiltKind.bernoulli.eigenvalue n γ)⁻¹ *
        (levelEigenfunction .bernoulli a γ y / levelEigenfunction .bernoulli a γ x) *
          kernelPower (bernoulliMass a 1) n x y := by
  simpa only [LevelTiltKind.eigenvalue,inv_inv] using
    kernelPower_doob (bernoulliMass a 1) (bernoulliMass (tiltedRates .bernoulli a γ hγ) 1)
      (levelEigenfunction .bernoulli a γ) (fun x => (levelEigenfunction_pos _ a hγ x).ne')
      γ (bernoulliMass_tilt a hγ) n x y

/-- Proposition 6.3 for any number of geometric steps, including fields
whose tilted spread is at least one. -/
theorem geometricMass_tilt_power (a : Rates) {γ : ℝ}
    (hγ : LevelTiltKind.geometric.admissible γ) (n x y : ℕ) :
    kernelPower (geometricMass (tiltedRates .geometric a γ hγ) 1) n x y =
      (LevelTiltKind.geometric.eigenvalue n γ)⁻¹ *
        (levelEigenfunction .geometric a γ y / levelEigenfunction .geometric a γ x) *
          kernelPower (geometricMass a 1) n x y := by
  simpa only [LevelTiltKind.eigenvalue,inv_pow] using
    kernelPower_doob (geometricMass a 1) (geometricMass (tiltedRates .geometric a γ hγ) 1)
      (levelEigenfunction .geometric a γ) (fun x => (levelEigenfunction_pos _ a hγ x).ne')
      γ⁻¹ (geometricMass_tilt a hγ) n x y

end InhomogeneousModels
