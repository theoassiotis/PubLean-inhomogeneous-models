module

public import InhomogeneousModels.LevelTiltScalarDiscrete

@[expose] public section
open scoped BigOperators NNReal
noncomputable section
attribute [local instance] Classical.propDecidable
namespace InhomogeneousModels

private theorem birth_tilt_balance (a : Rates) {γ : ℝ}
    (hγ : LevelTiltKind.pureBirth.admissible γ) (x y : ℕ) :
    (a.atSite x+γ) * (levelEigenfunction .pureBirth a γ y / levelEigenfunction .pureBirth a γ (x+1)) =
      a.atSite x * (levelEigenfunction .pureBirth a γ y / levelEigenfunction .pureBirth a γ x) := by
  have hx := (levelEigenfunction_pos .pureBirth a hγ x).ne'
  have ha := (a.atSite_pos x).ne'
  have hb : a.atSite x+γ ≠ 0 := (tiltedRates .pureBirth a γ hγ).atSite_pos x |>.ne'
  rw [levelEigenfunction_succ]
  simp only [LevelTiltKind.node,neg_div,sub_neg_eq_add]
  field_simp

/-- The Doob expression has exactly the shifted pure-birth generator.
This is the direct scalar rate computation in Proposition 6.3. -/
theorem birth_tilt_doob_hasDerivAt (a : Rates) {γ : ℝ}
    (hγ : LevelTiltKind.pureBirth.admissible γ) (t : ℝ) (x y : ℕ) :
    HasDerivAt (fun s : ℝ => Real.exp (-γ*s) *
      (levelEigenfunction .pureBirth a γ y / levelEigenfunction .pureBirth a γ x) * birthMass a s x y)
      ((a.atSite x+γ) * (Real.exp (-γ*t) *
        (levelEigenfunction .pureBirth a γ y / levelEigenfunction .pureBirth a γ (x+1)) * birthMass a t (x+1) y -
        Real.exp (-γ*t) * (levelEigenfunction .pureBirth a γ y / levelEigenfunction .pureBirth a γ x) *
          birthMass a t x y)) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (-γ*s)) (-γ*Real.exp (-γ*t)) t := by
    simpa only [id_eq,mul_comm,mul_one] using ((hasDerivAt_id t).const_mul (-γ)).exp
  have hd := (he.mul_const (levelEigenfunction .pureBirth a γ y / levelEigenfunction .pureBirth a γ x)).mul
    (birthMass_hasDerivAt a t x y)
  convert hd using 1
  linear_combination (Real.exp (-γ*t) * birthMass a t (x+1) y) * birth_tilt_balance a hγ x y

/-- Proposition 6.3 for the actual uniformized continuous-time laws.
Upper triangular support and the checked backward uniqueness theorem turn
the shifted-generator computation into equality of the transition laws. -/
theorem birthMass_tilt (a : Rates) {γ : ℝ}
    (hγ : LevelTiltKind.pureBirth.admissible γ) (t : ℝ≥0) (x y : ℕ) :
    birthMass (tiltedRates .pureBirth a γ hγ) t x y =
      (LevelTiltKind.pureBirth.eigenvalue t γ)⁻¹ *
        (levelEigenfunction .pureBirth a γ y / levelEigenfunction .pureBirth a γ x) * birthMass a t x y := by
  let b := tiltedRates .pureBirth a γ hγ
  let F : ℝ → ℕ → ℕ → ℂ := fun s x y => (birthMass b s x y : ℂ)
  let G : ℝ → ℕ → ℕ → ℂ := fun s x y =>
    (Real.exp (-γ*s) * (levelEigenfunction .pureBirth a γ y / levelEigenfunction .pureBirth a γ x) *
      birthMass a s x y : ℝ)
  have hF : ∀ s, 0 ≤ s → ∀ x y, HasDerivAt (fun r => F r x y)
      ((b.atSite x : ℂ) * (F s (x+1) y-F s x y)) s := by
    intro s hs x y
    simpa only [F,Complex.ofReal_mul,Complex.ofReal_sub] using (birthMass_hasDerivAt b s x y).ofReal_comp
  have hG : ∀ s, 0 ≤ s → ∀ x y, HasDerivAt (fun r => G r x y)
      ((b.atSite x : ℂ) * (G s (x+1) y-G s x y)) s := by
    intro s hs x y
    simpa only [G,b,tiltedRates_atSite,LevelTiltKind.rate,Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_add] using (birth_tilt_doob_hasDerivAt a hγ s x y).ofReal_comp
  have hzero (x y : ℕ) : F 0 x y = G 0 x y := by
    simp only [F,G,birthMass_zero,mul_zero,Real.exp_zero,one_mul]
    by_cases h : x = y
    · subst y
      simp [delta,div_self (levelEigenfunction_pos .pureBirth a hγ x).ne']
    · simp [delta,h]
  have hFtri : ∀ s, 0 ≤ s → ∀ x y, y < x → F s x y = 0 := by
    intro s hs x y hxy
    simp only [F,birthMass_eq_zero_of_lt b s x y hxy,Complex.ofReal_zero]
  have hGtri : ∀ s, 0 ≤ s → ∀ x y, y < x → G s x y = 0 := by
    intro s hs x y hxy
    simp only [G,birthMass_eq_zero_of_lt a s x y hxy,mul_zero,Complex.ofReal_zero]
  have h := birth_backward_unique b F G hF hG hzero hFtri hGtri t t.property x y
  have hr : birthMass b t x y = Real.exp (-γ*(t : ℝ)) *
      (levelEigenfunction .pureBirth a γ y / levelEigenfunction .pureBirth a γ x) * birthMass a t x y :=
    Complex.ofReal_injective h
  rw [hr]
  have he : Real.exp (-γ*(t : ℝ)) = (Real.exp ((t : ℝ)*γ))⁻¹ := by
    rw [show -γ*(t : ℝ) = -((t : ℝ)*γ) by ring,Real.exp_neg]
  rw [he]
  rfl

end InhomogeneousModels
