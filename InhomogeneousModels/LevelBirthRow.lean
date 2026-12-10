module

public import InhomogeneousModels.LevelSourceWeights
public import InhomogeneousModels.LevelTiltScalarBirth
public import InhomogeneousModels.LevelBirthReferencePair

/-! Continuous-time row weights from (15) and their derivative at zero.
The shift of the underlying killed generator follows from Proposition 6.3. -/
@[expose] public section

open scoped BigOperators NNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels

/-- The real birth kernel in (15), using the positive polynomial weight. -/
def levelBirthRow (a : Rates) {n : ℕ} (u : Fin n → ℝ) (t : ℝ) (x y : W n) : ℝ :=
  Real.exp (-t * ∑ i, u i) * (levelWeight a u y / levelWeight a u x) * birthKilledMinor a t x y

/-- The local row generator, obtained by differentiating the normalization
factor and the unshifted killed kernel. -/
def levelBirthGenerator (a : Rates) {n : ℕ} (u : Fin n → ℝ) (x y : W n) : ℝ :=
  (levelWeight a u y / levelWeight a u x) * birthKilledGenerator a x y -
    (∑ i, u i) * delta x.val y.val

@[simp] theorem levelBirthRow_zero (a : Rates) {n : ℕ} {u : Fin n → ℝ}
    (hu : ∀ i, 0 ≤ u i) (x y : W n) :
    levelBirthRow a u 0 x y = (DetStructures.delta x y : ℝ) := by
  by_cases h : x = y
  · subst y
    simp [levelBirthRow, delta, DetStructures.delta, div_self (levelWeight_pos a hu x).ne']
  · have hv : x.val ≠ y.val := fun e => h (Subtype.ext e)
    simp [levelBirthRow, delta, DetStructures.delta, h, hv]

theorem levelBirthRow_hasDerivAt_zero (a : Rates) {n : ℕ} {u : Fin n → ℝ}
    (hu : ∀ i, 0 ≤ u i) (x y : W n) :
    HasDerivAt (fun t => levelBirthRow a u t x y) (levelBirthGenerator a u x y) 0 := by
  have he := (((hasDerivAt_id (0 : ℝ)).neg.mul_const (∑ i, u i)).exp.mul_const
    (levelWeight a u y / levelWeight a u x))
  have hd := he.mul (birthKilledMinor_hasDerivAt_zero a x y)
  apply hd.congr_deriv
  rw [birthKilledMinor_zero]
  unfold levelBirthGenerator
  by_cases h : x = y
  · subst y
    simp [delta, div_self (levelWeight_pos a hu x).ne']
    ring
  · have hv : x.val ≠ y.val := fun e => h (Subtype.ext e)
    simp [delta,hv]

/-- Applying the one-coordinate Doob change of density in every component
gives the shifted killed determinant before taking its derivative. -/
theorem birthKilledMinor_tilt (a : Rates) {v : ℝ} (hv : 0 ≤ v) (t : ℝ≥0)
    {n : ℕ} (x y : W n) :
    birthKilledMinor (tiltedRates .pureBirth a v hv) t x y =
      Real.exp (-(t : ℝ) * ((n : ℝ) * v)) *
        (levelRowGauge a v y / levelRowGauge a v x) * birthKilledMinor a t x y := by
  let e (k : ℕ) := LevelAlternantBranching.segmentProduct (fun i => (a.atSite i)⁻¹) v 0 k
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => birthMass a t (x.val i) (y.val j)
  let c := Real.exp (-((t : ℝ) * v))
  have hm : (Matrix.of fun i j => birthMass (tiltedRates .pureBirth a v hv) t (x.val i) (y.val j)) =
      c • (Matrix.of fun i j => (e (x.val i))⁻¹ * (e (y.val j) * M i j)) := by
    ext i j
    rw [Matrix.of_apply, birthMass_tilt a hv t,
      levelEigenfunction_eq_segmentProduct, levelEigenfunction_eq_segmentProduct]
    change (Real.exp ((t : ℝ) * v))⁻¹ *
      (LevelAlternantBranching.segmentProduct (fun i => (a.atSite i)⁻¹) (-(-v)) 0 (y.val j) /
        LevelAlternantBranching.segmentProduct (fun i => (a.atSite i)⁻¹) (-(-v)) 0 (x.val i)) *
        birthMass a t (x.val i) (y.val j) = _
    simp only [neg_neg, ← Real.exp_neg, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    change c * (e (y.val j) / e (x.val i)) * M i j = c * ((e (x.val i))⁻¹ * (e (y.val j) * M i j))
    ring
  unfold birthKilledMinor birthRawMinor
  rw [hm, Matrix.det_smul, Fintype.card_fin]
  change c ^ n * (Matrix.of (fun i j => (e (x.val i))⁻¹ *
    (Matrix.of fun i j => e (y.val j) * M i j) i j)).det = _
  rw [Matrix.det_mul_column, Matrix.det_mul_row, Finset.prod_inv_distrib]
  have hc : c ^ n = Real.exp (-(t : ℝ) * ((n : ℝ) * v)) := by
    unfold c
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hc]
  change _ * ((levelRowGauge a v x)⁻¹ * (levelRowGauge a v y * M.det)) =
    _ * (levelRowGauge a v y / levelRowGauge a v x) * M.det
  ring

/-- The constant last-level shift changes the killed generator by conjugacy
and the diagonal correction (ngamma). -/
theorem birthKilledGenerator_tilt (a : Rates) {v : ℝ} (hv : 0 ≤ v)
    {n : ℕ} (x y : W n) :
    birthKilledGenerator (tiltedRates .pureBirth a v hv) x y =
      (levelRowGauge a v y / levelRowGauge a v x) * birthKilledGenerator a x y -
        ((n : ℝ) * v) * delta x.val y.val := by
  let g := levelRowGauge a v y / levelRowGauge a v x
  let d := (n : ℝ) * v
  have h := (((hasDerivAt_id (0 : ℝ)).neg.mul_const d).exp.mul_const g).mul
    (birthKilledMinor_hasDerivAt_zero a x y)
  have hc : HasDerivAt (fun t => Real.exp (-t * d) * g * birthKilledMinor a t x y)
      (g * birthKilledGenerator a x y - d * delta x.val y.val) 0 := by
    apply h.congr_deriv
    rw [birthKilledMinor_zero]
    by_cases hxy : x = y
    · subst y
      simp [g,delta,div_self (levelRowGauge_pos a hv x).ne']
      ring
    · have hn : x.val ≠ y.val := fun e => hxy (Subtype.ext e)
      simp [delta, hn]
  have hfe : ∀ t ∈ Set.Ici (0 : ℝ), birthKilledMinor (tiltedRates .pureBirth a v hv) t x y =
      Real.exp (-t * d) * g * birthKilledMinor a t x y := fun t ht =>
    birthKilledMinor_tilt a hv (⟨t, ht⟩ : ℝ≥0) x y
  have hd := hc.hasDerivWithinAt.congr hfe (hfe 0 (le_refl 0))
  exact ((birthKilledMinor_hasDerivAt_zero (tiltedRates .pureBirth a v hv) x y).hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Ici 0)).symm.trans (hd.derivWithin (uniqueDiffWithinAt_Ici 0))

/-- Identification of the real continuous-time row with the author's
normalized determinant, on the original scalar contour. -/
theorem levelBirthRow_eq_levelRowKernel {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) (t : ℝ≥0) {n : ℕ} (u : Fin n → ℝ) (x y : W n) :
    (levelBirthRow a u t x y : ℂ) = levelRowKernel a C .pureBirth t u x y := by
  have hm : (birthKilledMinor a t x y : ℂ) = rowMinor a C (birthSymbol t) x y := by
    change Complex.ofRealHom (Matrix.of (fun i j : Fin n => birthMass a t (x.val i) (y.val j))).det =
      (Matrix.of fun i j : Fin n => toeplitz a C (birthSymbol t) (x.val i) (y.val j)).det
    rw [Complex.ofRealHom.map_det]
    congr 1
    ext i j
    exact (lemma314 a R C hR hC t (x.val i) (y.val j)).symm
  have hy := levelAlternant_eq_branching_real a y u
  have hx := levelAlternant_eq_branching_real a x u
  have he : (∏ i : Fin n, (Real.exp ((t : ℝ) * u i) : ℂ)⁻¹) =
      (Real.exp (-(t : ℝ) * ∑ i, u i) : ℂ) := by
    simp_rw [← Complex.ofReal_inv]
    rw [← Complex.ofReal_prod]
    congr 1
    simp only [← Real.exp_neg, ← Real.exp_sum]
    rw [Finset.sum_neg_distrib, Finset.mul_sum]
    simp only [neg_mul, Finset.sum_neg_distrib]
  unfold levelBirthRow levelRowKernel
  simp only [LevelTiltKind.node, Complex.ofReal_neg, neg_neg, LevelTiltKind.eigenvalue,
    LevelTiltKind.symbol, Complex.ofReal_mul, Complex.ofReal_div]
  rw [hm, he, hy, hx]
  rfl

end InhomogeneousModels
