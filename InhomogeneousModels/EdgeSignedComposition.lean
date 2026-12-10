module

public import InhomogeneousModels.EdgeCoordinates
public import InhomogeneousModels.ContinuousGibbs
public import InhomogeneousModels.RowDerivative
public import InhomogeneousModels.RowIntertwining

@[expose] public section

open scoped BigOperators

noncomputable section

namespace InhomogeneousModels

private theorem kernelPower_eq_zero_of_forward_bound {D : ℕ → ℕ → ℂ}
    (hD : ∀ x y, x + 1 < y → D x y = 0) (k x y : ℕ) (hxy : x + k < y) :
    kernelPower D k x y = 0 := by
  induction k generalizing x with
  | zero =>
    simp [kernelPower, delta, show x ≠ y by omega]
  | succ k ih =>
    unfold kernelPower compose
    have hz (u : ℕ) : D x u * kernelPower D k u y = 0 := by
      by_cases hu : x + 1 < u
      · rw [hD x u hu, zero_mul]
      · rw [ih u (by omega), mul_zero]
    simp only [hz, tsum_zero]

private theorem psiRightInv_forward_bound (a : Rates) (x y : ℕ) (hxy : x + 1 < y) :
    psiRightInv a x y = 0 := by
  simp [psiRightInv, delta, show x ≠ y by omega, show x + 1 ≠ y by omega]

private theorem psiLeftInv_forward_bound (a : Rates) (x y : ℕ) (hxy : x + 1 < y) :
    psiLeftInv a x y = 0 := by
  simp [psiLeftInv, delta, show x ≠ y by omega, show x + 1 ≠ y by omega]

/-- Finite support of the inverse-edge rows justifies the Cauchy–Binet
contraction of the first two determinant factors in §9. -/
private theorem signed_edge_composition {N : ℕ} (a : Rates) (C : Contour) (f : ℂ → ℂ)
    (D : ℕ → ℕ → ℂ) (hD : ∀ x y, x + 1 < y → D x y = 0)
    (x k : Fin (N + 1) → ℕ) (z : Array (N + 1)) :
    signedComposition (fun (_ : Unit) v => Matrix.det (fun i j : Fin (N + 1) =>
        kernelPower D (k i) (x i) (v.val j))) (rowMinor a C f) (hatTower a) () z =
      Matrix.det (fun i j : Fin (N + 1) =>
        compose (kernelPower D (k i)) (toeplitz a C f) (x i) ((topRow z).val j)) *
      gibbsWeight a z := by
  let A : Matrix (Fin (N + 1)) ℕ ℂ := fun i u => kernelPower D (k i) (x i) u
  let B : Matrix ℕ (Fin (N + 1)) ℂ := fun u j => toeplitz a C f u ((topRow z).val j)
  let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := fun i j => ∑' u, A i u * B u j
  have hzero (i : Fin (N + 1)) (u : ℕ) (hu : u ∉ Finset.range (x i + k i + 1)) : A i u = 0 :=
    kernelPower_eq_zero_of_forward_bound hD (k i) (x i) u (by have := Finset.mem_range.not.mp hu; omega)
  have hentry (i j : Fin (N + 1)) : Summable (fun u => A i u * B u j) :=
    summable_of_ne_finset_zero (s := Finset.range (x i + k i + 1)) (by
      intro u hu; rw [hzero i u hu, zero_mul])
  have hnorm (i j : Fin (N + 1)) : Summable (fun u => ‖A i u * B u j‖) :=
    summable_of_ne_finset_zero (s := Finset.range (x i + k i + 1)) (by
      intro u hu; rw [hzero i u hu, zero_mul, norm_zero])
  have hCB := ComplexCauchyBinet.determinant_comp A B M (fun i j => (hentry i j).hasSum) hnorm
  have htop (v : W (N + 1)) :
      (∑' w : W (N + 1), rowMinor a C f v w * hatTower a w z) =
        rowMinor a C f v (topRow z) * gibbsWeight a z := by
    rw [tsum_eq_single (topRow z)]
    · simp [hatTower]
    · intro w hw
      rw [hatTower, ite_eq_right hw, mul_zero]
  unfold signedComposition
  simp_rw [htop, ← mul_assoc]
  rw [tsum_mul_right]
  exact congrArg (fun m : ℂ => m * gibbsWeight a z) hCB.tsum_eq

/-- The first product identity of Theorem 9.6, with the literal inverse link. -/
theorem signedComposition_right_eq_rightSignedFormula (a : Rates) (C : Contour) (f : ℂ → ℂ)
    {N : ℕ} (x : W (N + 1)) (z : Array (N + 1)) :
    signedComposition (inverseRightHat a) (rowMinor a C f) (hatTower a) x z =
      rightSignedFormula a C f x z :=
  signed_edge_composition a C f (psiRightInv a) (psiRightInv_forward_bound a) x.val
    (fun i => N - i.val) z

/-- The second product identity of Theorem 9.6, including edge starts at zero. -/
theorem signedComposition_left_eq_leftSignedFormula (a : Rates) (C : Contour) (f : ℂ → ℂ)
    {N : ℕ} (x : WeakW (N + 1)) (z : Array (N + 1)) :
    signedComposition (inverseLeftHat a) (rowMinor a C f) (hatTower a) x z =
      leftSignedFormula a C f x z :=
  signed_edge_composition a C f (psiLeftInv a) (psiLeftInv_forward_bound a) x.val
    (fun i => i.val) z


/-- A stochastic row transition mixed with the normalized top-row fibres
has an absolutely summable unnormalized determinant mass. -/
private theorem summable_norm_rowMinor_gibbs {N : ℕ} (a : Rates) (C : Contour) (f : ℂ → ℂ)
    (hP : Stochastic (rowTransition a C f (N := N + 1))) (v : W (N + 1)) :
    Summable (fun z : Array (N + 1) => ‖rowMinor a C f v (topRow z) * gibbsWeight a z‖) := by
  let P (w : W (N + 1)) := (rowTransition a C f v w).re
  let G (w : W (N + 1)) (z : Array (N + 1)) := (hatTower a w z / (rowH a (N + 1) w : ℂ)).re
  have hG (w : W (N + 1)) : HasSum (G w) 1 := by
    simpa only [G, Complex.reCLM_apply, Complex.one_re] using
      Complex.reCLM.hasSum (hatTower_normalized_hasSum a w)
  have hprod : Summable (fun p : W (N + 1) × Array (N + 1) => P p.1 * G p.1 p.2) := by
    apply (summable_prod_of_nonneg (fun p =>
      mul_nonneg ((hP v).1 p.1).2 (hatTower_normalized_re_nonneg a p.1 p.2))).mpr
    refine ⟨fun w => ((hG w).summable.mul_left (P w)), ?_⟩
    change Summable (fun w => ∑' z, P w * G w z)
    simp_rw [tsum_mul_left, (hG _).tsum_eq, mul_one]
    exact (hP v).2.summable
  have hs := (hprod.comp_injective (show Function.Injective (fun z : Array (N + 1) => (topRow z, z))
    from fun _ _ he => congrArg Prod.snd he)).mul_left (rowH a (N + 1) v)
  refine hs.congr (fun z => ?_)
  have hg : gibbsWeight a z = ((gibbsWeight a z).re : ℂ) := by rw [gibbsWeight_eq_real]; rfl
  have hw : G (topRow z) z = (gibbsWeight a z).re / rowH a (N + 1) (topRow z) := by
    simp [G, hatTower, Complex.div_ofReal_re]
  have hp := ((hP v).1 (topRow z)).1
  have he : rowMinor a C f v (topRow z) * gibbsWeight a z =
      ((rowH a (N + 1) v * (P (topRow z) * G (topRow z) z) : ℝ) : ℂ) := by
    simp only [hw, Complex.ofReal_mul, Complex.ofReal_div]
    rw [← hg, ← show rowTransition a C f v (topRow z) = (P (topRow z) : ℂ) from hp,
      rowTransition_eq_rowHKernel, rowHKernel]
    field_simp [rowH_cast_ne_zero a v, rowH_cast_ne_zero a (topRow z)]
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  · rfl
  · exact mul_nonneg (rowH_pos a v).le
      (mul_nonneg ((hP v).1 (topRow z)).2 (hatTower_normalized_re_nonneg a (topRow z) z))

private theorem summable_norm_signed_edge_formula {N : ℕ} (a : Rates) (C : Contour) (f : ℂ → ℂ)
    (hP : Stochastic (rowTransition a C f (N := N + 1)))
    (D : ℕ → ℕ → ℂ) (hD : ∀ x y, x + 1 < y → D x y = 0) (x k : Fin (N + 1) → ℕ) :
    Summable (fun z : Array (N + 1) => ‖Matrix.det (fun i j : Fin (N + 1) =>
      compose (kernelPower D (k i)) (toeplitz a C f) (x i) ((topRow z).val j)) * gibbsWeight a z‖) := by
  classical
  open DetStructures.KM.CountableCauchyBinet in
  let B := (∑ i : Fin (N + 1), (x i + k i)) + 1
  let V := box (N + 1) B
  let coeff (v : W (N + 1)) := Matrix.det (fun i j : Fin (N + 1) => kernelPower D (k i) (x i) (v.val j))
  let term (v : W (N + 1)) (z : Array (N + 1)) :=
    coeff v * (rowMinor a C f v (topRow z) * gibbsWeight a z)
  have hz (z : Array (N + 1)) :
      Matrix.det (fun i j : Fin (N + 1) =>
        compose (kernelPower D (k i)) (toeplitz a C f) (x i) ((topRow z).val j)) * gibbsWeight a z =
      ∑ v ∈ V, term v z := by
    rw [← signed_edge_composition a C f D hD x k z]
    unfold signedComposition
    simp only [hatTower]
    have hf (v : W (N + 1)) :
        (∑' w : W (N + 1), rowMinor a C f v w * (if w = topRow z then gibbsWeight a z else 0)) =
        rowMinor a C f v (topRow z) * gibbsWeight a z := by
      rw [tsum_eq_single (topRow z)]
      · simp
      · intro w hw; rw [ite_eq_right hw, mul_zero]
    simp_rw [hf]
    apply tsum_eq_sum
    intro v hv
    have hj : ∃ j, B ≤ v.val j := by
      have hn : ¬ ∀ i, v.val i < B := fun h => hv ((mem_box v).mpr h)
      push Not at hn
      exact hn
    obtain ⟨j, hj⟩ := hj
    have hv0 : coeff v = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero j
      intro i
      apply kernelPower_eq_zero_of_forward_bound hD
      exact (Nat.lt_succ_of_le (Finset.single_le_sum (f := fun i => x i + k i)
        (fun i _ => Nat.zero_le (x i + k i)) (Finset.mem_univ i))).trans_le hj
    change term v z = 0
    unfold term
    rw [hv0, zero_mul]
  simp_rw [hz]
  have hs : Summable (fun z => ∑ v ∈ V, ‖term v z‖) := by
    apply summable_sum
    intro v _
    simpa only [term, norm_mul] using (summable_norm_rowMinor_gibbs a C f hP v).mul_left ‖coeff v‖
  exact hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => norm_sum_le _ _)

/-- The right signed-array masses have finite total variation whenever the
row kernel is stochastic. The edge pushforward still needs its own identity. -/
theorem rightSignedFormula_summable_norm {N : ℕ} (a : Rates) (C : Contour) (f : ℂ → ℂ)
    (hP : Stochastic (rowTransition a C f (N := N + 1))) (x : W (N + 1)) :
    Summable (fun z => ‖rightSignedFormula a C f x z‖) :=
  summable_norm_signed_edge_formula a C f hP (psiRightInv a) (psiRightInv_forward_bound a) x.val
    (fun i => N - i.val)

/-- The left signed-array masses have finite total variation, including at zero. -/
theorem leftSignedFormula_summable_norm {N : ℕ} (a : Rates) (C : Contour) (f : ℂ → ℂ)
    (hP : Stochastic (rowTransition a C f (N := N + 1))) (x : WeakW (N + 1)) :
    Summable (fun z => ‖leftSignedFormula a C f x z‖) :=
  summable_norm_signed_edge_formula a C f hP (psiLeftInv a) (psiLeftInv_forward_bound a) x.val
    (fun i => i.val)


private theorem conj_kernelPower {D : ℕ → ℕ → ℂ}
    (hD : ∀ x y, starRingEnd ℂ (D x y) = D x y) (k x y : ℕ) :
    starRingEnd ℂ (kernelPower D k x y) = kernelPower D k x y := by
  induction k generalizing x with
  | zero => by_cases h : x = y <;> simp [kernelPower, delta, h]
  | succ k ih =>
    unfold kernelPower compose
    simp only [Complex.conj_tsum, map_mul, hD, ih]

private theorem signed_edge_formula_real {N : ℕ} (a : Rates) (C : Contour) (f : ℂ → ℂ)
    (hP : Stochastic (rowTransition a C f (N := N + 1)))
    (D : ℕ → ℕ → ℂ) (hD : ∀ x y, x + 1 < y → D x y = 0)
    (hreal : ∀ x y, starRingEnd ℂ (D x y) = D x y)
    (x k : Fin (N + 1) → ℕ) (z : Array (N + 1)) :
    let w := Matrix.det (fun i j : Fin (N + 1) =>
      compose (kernelPower D (k i)) (toeplitz a C f) (x i) ((topRow z).val j)) * gibbsWeight a z
    w = (w.re : ℂ) := by
  dsimp only
  rw [← signed_edge_composition a C f D hD x k z]
  symm
  apply Complex.conj_eq_iff_re.mp
  have hdet (v : W (N + 1)) : starRingEnd ℂ (Matrix.det (fun i j : Fin (N + 1) =>
      kernelPower D (k i) (x i) (v.val j))) = Matrix.det (fun i j : Fin (N + 1) =>
        kernelPower D (k i) (x i) (v.val j)) := by
    let A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
      fun i j => kernelPower D (k i) (x i) (v.val j)
    change starRingEnd ℂ A.det = A.det
    rw [(starRingEnd ℂ).map_det A]
    congr 1
    ext i j
    exact conj_kernelPower hreal _ _ _
  have hrow (v w : W (N + 1)) : starRingEnd ℂ (rowMinor a C f v w) = rowMinor a C f v w := by
    have he : rowMinor a C f v w = (rowH a (N + 1) v : ℂ) / (rowH a (N + 1) w : ℂ) *
        rowTransition a C f v w := by
      rw [rowTransition_eq_rowHKernel, rowHKernel]
      field_simp [rowH_cast_ne_zero a v, rowH_cast_ne_zero a w]
    rw [he, ((hP v).1 w).1]
    simp
  have hh (v : W (N + 1)) : starRingEnd ℂ (hatTower a v z) = hatTower a v z := by
    unfold hatTower
    by_cases hv : v = topRow z <;> simp [hv, gibbsWeight_eq_real]
  unfold signedComposition
  simp only [Complex.conj_tsum, map_mul, hdet, hrow, hh]

/-- The right determinant weights are real under the stochastic row premise. -/
theorem rightSignedFormula_real {N : ℕ} (a : Rates) (C : Contour) (f : ℂ → ℂ)
    (hP : Stochastic (rowTransition a C f (N := N + 1))) (x : W (N + 1)) (z : Array (N + 1)) :
    rightSignedFormula a C f x z = ((rightSignedFormula a C f x z).re : ℂ) :=
  signed_edge_formula_real a C f hP (psiRightInv a) (psiRightInv_forward_bound a)
    (fun u v => by by_cases h₁ : u = v <;> by_cases h₂ : u + 1 = v <;> simp [psiRightInv, delta, h₁, h₂])
    x.val (fun i => N - i.val) z

/-- The left determinant weights are real under the stochastic row premise. -/
theorem leftSignedFormula_real {N : ℕ} (a : Rates) (C : Contour) (f : ℂ → ℂ)
    (hP : Stochastic (rowTransition a C f (N := N + 1))) (x : WeakW (N + 1)) (z : Array (N + 1)) :
    leftSignedFormula a C f x z = ((leftSignedFormula a C f x z).re : ℂ) :=
  signed_edge_formula_real a C f hP (psiLeftInv a) (psiLeftInv_forward_bound a)
    (fun u v => by by_cases h₁ : u = v <;> by_cases h₂ : u + 1 = v <;> simp [psiLeftInv, delta, h₁, h₂])
    x.val (fun i => i.val) z

/-- The real right weights are absolutely summable on the countable array carrier. -/
theorem rightSignedFormula_summable_abs_re {N : ℕ} (a : Rates) (C : Contour) (f : ℂ → ℂ)
    (hP : Stochastic (rowTransition a C f (N := N + 1))) (x : W (N + 1)) :
    Summable (fun z => |(rightSignedFormula a C f x z).re|) :=
  (rightSignedFormula_summable_norm a C f hP x).of_nonneg_of_le
    (fun _ => abs_nonneg _) (fun _ => Complex.abs_re_le_norm _)

/-- The real left weights are absolutely summable on the countable array carrier. -/
theorem leftSignedFormula_summable_abs_re {N : ℕ} (a : Rates) (C : Contour) (f : ℂ → ℂ)
    (hP : Stochastic (rowTransition a C f (N := N + 1))) (x : WeakW (N + 1)) :
    Summable (fun z => |(leftSignedFormula a C f x z).re|) :=
  (leftSignedFormula_summable_norm a C f hP x).of_nonneg_of_le
    (fun _ => abs_nonneg _) (fun _ => Complex.abs_re_le_norm _)

end InhomogeneousModels
