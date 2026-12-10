module

public import InhomogeneousModels.LevelAlternantRecursion

                                                                           
                                                                     
                                                 
@[expose] public section

open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels

open LevelAlternantBranching (segmentProduct rawMatrix rawMatrix_recursion)

private theorem rawMatrix_det_eq_branching {A : Type*} [CommRing A] [IsDomain A]
    (r : ℕ → A) {n : ℕ} (u : Fin n → A) (y : W n)
    (hnz : ∀ i x, segmentProduct r (u i) 0 x ≠ 0) :
    (rawMatrix r u y).det = (Matrix.vandermonde u).det * branchingLevelWeight r n y u := by
  induction n with
  | zero => simp [branchingLevelWeight]
  | succ n ih =>
    have hinner (x : W n) : (rawMatrix r (fun i => u i.castSucc) x).det =
        (Matrix.vandermonde (u ∘ Fin.castSucc)).det * branchingLevelWeight r n x (u ∘ Fin.castSucc) :=
      ih (u ∘ Fin.castSucc) x (fun i j => hnz i.castSucc j)
    rw [rawMatrix_recursion r u y (fun j => hnz (Fin.last n) (y.val j)), det_vandermonde_last,
      branchingLevelWeight]
    simp_rw [hinner, levelBranch, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring

private theorem eval₂_positiveRatePolynomial {A : Type*} [CommRing A] (f : ℂ →+* A)
    (a : Rates) (j : ℕ) (u : A) :
    (positiveRatePolynomial a j).eval₂ f u =
      segmentProduct (fun k => f (a.atSite k : ℂ)⁻¹) u 0 j := by
  change Polynomial.eval₂RingHom f u (positiveRatePolynomial a j) = _
  simp [positiveRatePolynomial, segmentProduct, Nat.Ico_zero_eq_range]

/-- Polynomial identity corresponding to the determinant recursion in
Proposition 6.9. Evaluating at coincident parameters never uses division. -/
theorem levelAlternantPolynomial_eq_branching (a : Rates) {n : ℕ} (y : W n) :
    levelAlternantPolynomial a y = branchingLevelWeight
      (fun k => MvPolynomial.C ((a.atSite k : ℂ)⁻¹)) n y MvPolynomial.X := by
  let r (k : ℕ) : MvPolynomial (Fin n) ℂ := MvPolynomial.C ((a.atSite k : ℂ)⁻¹)
  have hnonzero (i : Fin n) (x : ℕ) : segmentProduct r (MvPolynomial.X i) 0 x ≠ 0 := by
    intro h
    have hc := congrArg (MvPolynomial.eval (fun _ : Fin n => (0 : ℂ))) h
    simp [r, segmentProduct] at hc
  have hmatrix : (KM.MultivariatePolynomial.determinantPolynomial
      (fun j => positiveRatePolynomial a (y.val j))) = (rawMatrix r MvPolynomial.X y).det := by
    unfold KM.MultivariatePolynomial.determinantPolynomial
    rw [← Matrix.det_transpose (rawMatrix r MvPolynomial.X y)]
    congr 1
    apply Matrix.ext
    intro i j
    exact eval₂_positiveRatePolynomial MvPolynomial.C a (y.val i) (MvPolynomial.X j)
  apply KM.MultivariatePolynomial.extension_unique
  rw [hmatrix, KM.MultivariatePolynomial.vandermondePolynomial]
  exact rawMatrix_det_eq_branching r MvPolynomial.X y hnonzero

/-- The real spectral parameter value of the polynomial is the positive
finite recursion. This directly identifies the denominator on the full
nonpositive source-node domain, including all coincident groups. -/
theorem levelAlternant_eq_branching_real (a : Rates) {n : ℕ} (y : W n) (u : Fin n → ℝ) :
    levelAlternant a y (fun i => (u i : ℂ)) =
      Complex.ofReal (branchingLevelWeight (fun k => (a.atSite k)⁻¹) n y u) := by
  rw [levelAlternant, levelAlternantPolynomial_eq_branching, map_branchingLevelWeight]
  simp only [Function.comp_def, MvPolynomial.eval_C, MvPolynomial.eval_X]
  simpa only [Function.comp_def, Complex.ofRealHom_eq_coe, Complex.ofReal_inv] using
    (map_branchingLevelWeight Complex.ofRealHom (fun k => (a.atSite k)⁻¹) y u).symm

theorem levelAlternant_real_pos (a : Rates) {n : ℕ} (y : W n) {u : Fin n → ℝ}
    (hu : ∀ i, 0 ≤ u i) : 0 < (levelAlternant a y (fun i => (u i : ℂ))).re := by
  rw [levelAlternant_eq_branching_real, Complex.ofReal_re]
  exact branchingLevelWeight_pos (fun k => inv_pos.mpr (a.atSite_pos k)) y hu

theorem levelAlternant_ne_zero (a : Rates) {n : ℕ} (y : W n) {u : Fin n → ℝ}
    (hu : ∀ i, 0 ≤ u i) : levelAlternant a y (fun i => (u i : ℂ)) ≠ 0 := by
  intro h
  simpa only [h, Complex.zero_re, lt_self_iff_false] using levelAlternant_real_pos a y hu

@[simp] theorem levelAlternant_at_zero (a : Rates) {n : ℕ} (y : W n) :
    levelAlternant a y (fun _ => 0) = (rowH a n y : ℂ) := by
  have h := levelAlternant_eq_branching_real a y (fun _ => 0)
  simpa only [Complex.ofReal_zero, branchingLevelWeight_at_zero] using h

/-- Symmetry of the polynomial quotient extends the parameter symmetry in
Theorem 2.24 to repeated nodes. -/
theorem levelAlternant_permute (a : Rates) {n : ℕ} (y : W n) (u : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) : levelAlternant a y (u ∘ σ) = levelAlternant a y u := by
  have hs := KM.MultivariatePolynomial.extension_isSymmetric
    (fun i : Fin n => positiveRatePolynomial a (y.val i)) σ
  exact (MvPolynomial.eval_rename σ u (levelAlternantPolynomial a y)).symm.trans
    (congrArg (MvPolynomial.eval u) hs)

theorem levelRowKernel_permute (a : Rates) (C : Contour) (kind : LevelTiltKind) (t : kind.Time)
    {n : ℕ} (γ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (x y : W n) :
    levelRowKernel a C kind t (γ ∘ σ) x y = levelRowKernel a C kind t γ x y := by
  unfold levelRowKernel
  change (∏ i : Fin n, (kind.eigenvalue t (γ (σ i)) : ℂ)⁻¹) *
      (levelAlternant a y ((fun i => -(kind.node (γ i) : ℂ)) ∘ σ) /
        levelAlternant a x ((fun i => -(kind.node (γ i) : ℂ)) ∘ σ)) * _ = _
  rw [Equiv.prod_comp σ (fun i => (kind.eigenvalue t (γ i) : ℂ)⁻¹),
    levelAlternant_permute, levelAlternant_permute]

end InhomogeneousModels
