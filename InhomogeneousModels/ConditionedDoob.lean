module

public import InhomogeneousModels.ConditionedSurvivalAlgebra
public import InhomogeneousModels.LevelAlternantIdentity

/-! Proposition 8.3 and the cancellation in Theorem 2.28. The determinant
in (102) is the unnormalised evaluation determinant. Its Vandermonde
is positive under drift separation and cancels from the transition. -/
@[expose] public section

noncomputable section
open scoped BigOperators

namespace InhomogeneousModels.ConditionedSurvival

/-- The real eigenfunction determinant used in (102) at the actual
source nodes from Lemma 6.2. -/
theorem eigenDet_coe_eq_alternant (a : Rates) (kind : LevelTiltKind) {n : ℕ}
    (γ : Fin n → ℝ) (x : W n) :
    (eigenDet (fun i => levelEigenfunction kind a (γ i)) x.val : ℂ) =
      (Matrix.vandermonde (fun i => -(kind.node (γ i) : ℂ))).det *
        levelAlternant a x (fun i => -(kind.node (γ i) : ℂ)) := by
  unfold eigenDet
  change Complex.ofRealHom _ = _
  rw [RingHom.map_det]
  have h : (Matrix.of (fun i j : Fin n => levelEigenfunction kind a (γ i) (x.val j))).map
      Complex.ofRealHom = Matrix.of (fun i j : Fin n => p a (x.val j) (kind.node (γ i) : ℂ)) := by
    ext i j
    exact levelEigenfunction_coe_eq_p kind a (γ i) (x.val j)
  change ((Matrix.of (fun i j : Fin n => levelEigenfunction kind a (γ i) (x.val j))).map
    Complex.ofRealHom).det = _
  rw [h]
  simpa only [neg_neg] using
    levelAlternant_factorization a x (fun i => -(kind.node (γ i) : ℂ))

theorem eigenDet_eq_branching (a : Rates) (kind : LevelTiltKind) {n : ℕ}
    (γ : Fin n → ℝ) (x : W n) :
    eigenDet (fun i => levelEigenfunction kind a (γ i)) x.val =
      (Matrix.vandermonde (fun i => -kind.node (γ i))).det *
        branchingLevelWeight (fun k => (a.atSite k)⁻¹) n x (fun i => -kind.node (γ i)) := by
  let u (i : Fin n) := -kind.node (γ i)
  apply Complex.ofReal_injective
  push_cast
  have hcast : (Complex.ofRealHom ((Matrix.vandermonde u).det)) =
      (Matrix.vandermonde (fun i => (u i : ℂ))).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.vandermonde]
  calc
    _ = (Matrix.vandermonde (fun i => (u i : ℂ))).det *
        levelAlternant a x (fun i => (u i : ℂ)) := by
      simpa only [u, Complex.ofReal_neg] using eigenDet_coe_eq_alternant a kind γ x
    _ = _ := by
      rw [levelAlternant_eq_branching_real, ← hcast]
      rfl

theorem eigenDet_pos (a : Rates) (kind : LevelTiltKind) {n : ℕ}
    (γ : Fin n → ℝ) (hγ : ∀ i, kind.admissible (γ i))
    (hu : StrictMono (fun i => -kind.node (γ i))) (x : W n) :
    0 < eigenDet (fun i => levelEigenfunction kind a (γ i)) x.val := by
  rw [eigenDet_eq_branching]
  apply mul_pos
  · rw [Matrix.det_vandermonde]
    exact Finset.prod_pos (fun i _ => Finset.prod_pos (fun j hj =>
      sub_pos.mpr (hu (Finset.mem_Ioi.mp hj))))
  · exact branchingLevelWeight_pos (fun k => inv_pos.mpr (a.atSite_pos k)) x
      (fun i => neg_nonneg.mpr (kind.node_nonpos (hγ i)))

/-- Positivity in Proposition 8.3 follows from the finite positive
branching recursion in Proposition 6.9 and the sign of the Vandermonde. -/
theorem survivalRatio_pos (a : Rates) (kind : LevelTiltKind) {n : ℕ}
    (γ : Fin n → ℝ) (hγ : ∀ i, kind.admissible (γ i))
    (hu : StrictMono (fun i => -kind.node (γ i))) (x : W n) :
    0 < survivalRatio (fun i => levelEigenfunction kind a (γ i)) x.val :=
  div_pos (eigenDet_pos a kind γ hγ hu x)
    (Finset.prod_pos (fun i _ => levelEigenfunction_pos kind a (hγ i) (x.val i)))

/-- Substitution of (102) into the survival Doob factor. The left-hand
prefactor is the finite-time density from Proposition 6.3, with inverse
eigenvalues. This equality uses exactly the transition defined in (15). -/
theorem gauge_mul_survivalRatio_eq_levelRowKernel
    (a : Rates) (C : Contour) (kind : LevelTiltKind) (t : kind.Time) {n : ℕ}
    (γ : Fin n → ℝ) (hγ : ∀ i, kind.admissible (γ i))
    (hu : StrictMono (fun i => -kind.node (γ i))) (x y : W n) :
    let h := fun i => levelEigenfunction kind a (γ i)
    (((∏ i, (kind.eigenvalue t (γ i))⁻¹) *
      (potential h y.val / potential h x.val) : ℝ) *
        rowMinor a C (kind.symbol t) x y) *
      (survivalRatio h y.val / survivalRatio h x.val : ℝ) =
      levelRowKernel a C kind t γ x y := by
  dsimp only
  let h := fun i => levelEigenfunction kind a (γ i)
  let u := fun i => -(kind.node (γ i) : ℂ)
  have hx : ((potential h x.val : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos (fun i _ => levelEigenfunction_pos kind a (hγ i) (x.val i))).ne'
  have hy : ((potential h y.val : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos (fun i _ => levelEigenfunction_pos kind a (hγ i) (y.val i))).ne'
  have hv : (Matrix.vandermonde u).det ≠ 0 := by
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i j he
    apply hu.injective
    have he' : (((-kind.node (γ i) : ℝ) : ℂ)) = ((-kind.node (γ j) : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_neg] using he
    exact Complex.ofReal_injective he'
  have hA : levelAlternant a x u ≠ 0 := by
    have he := levelAlternant_ne_zero a x (fun i => neg_nonneg.mpr (kind.node_nonpos (hγ i)))
    simpa only [u, Complex.ofReal_neg] using he
  unfold levelRowKernel survivalRatio
  push_cast
  rw [eigenDet_coe_eq_alternant, eigenDet_coe_eq_alternant]
  change ((∏ i, (kind.eigenvalue t (γ i) : ℂ)⁻¹) *
      ((potential h y.val : ℂ) / (potential h x.val : ℂ)) *
        rowMinor a C (kind.symbol t) x y) *
      (((Matrix.vandermonde u).det * levelAlternant a y u / (potential h y.val : ℂ)) /
        ((Matrix.vandermonde u).det * levelAlternant a x u / (potential h x.val : ℂ))) =
      (∏ i, (kind.eigenvalue t (γ i) : ℂ)⁻¹) *
        (levelAlternant a y u / levelAlternant a x u) * rowMinor a C (kind.symbol t) x y
  field_simp

end InhomogeneousModels.ConditionedSurvival
