module

public import InhomogeneousModels.EdgeSignedTransport
public import InhomogeneousModels.EdgeLinkInverseDefinitions
public import InhomogeneousModels.EdgeAutonomyContinuousGeometry

@[expose] public section

open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

private theorem psiRightPower_zero_of_lower (a : Rates) (k x y : ℕ) (h : y < x) :
    kernelPower (psiRight a) k x y = 0 := by
  induction k generalizing x with
  | zero => simp [kernelPower, delta, show x ≠ y by omega]
  | succ k ih =>
    unfold kernelPower compose
    have he (u : ℕ) : psiRight a x u * kernelPower (psiRight a) k u y = 0 := by
      by_cases hxu : x ≤ u
      · rw [ih u (h.trans_le hxu), mul_zero]
      · simp [psiRight, hxu]
    simp only [he, tsum_zero]

private theorem invRate_le (a : Rates) (u : ℕ) : (a.atSite u)⁻¹ ≤ a.lower⁻¹ :=
  (inv_le_inv₀ (a.atSite_pos u) a.lowerPositive).mpr (a.lower_le u)

private theorem psiLeftPower_norm_le (a : Rates) (k x y : ℕ) :
    ‖kernelPower (psiLeft a) k x y‖ ≤ a.lower⁻¹ ^ k * (x + 1 : ℝ) ^ k := by
  induction k generalizing x with
  | zero => by_cases h : x = y <;> simp [kernelPower, delta, h]
  | succ k ih =>
    unfold kernelPower compose
    rw [tsum_eq_sum (s := Finset.range x)]
    · calc
        _ ≤ ∑ u ∈ Finset.range x, ‖psiLeft a x u * kernelPower (psiLeft a) k u y‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _u ∈ Finset.range x, a.lower⁻¹ * (a.lower⁻¹ ^ k * (x + 1 : ℝ) ^ k) := by
          apply Finset.sum_le_sum
          intro u hu
          have hux := Finset.mem_range.mp hu
          rw [norm_mul, psiLeft, ite_eq_left hux, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (a.atSite_pos u)]
          apply mul_le_mul (invRate_le a u) ((ih u).trans ?_) (norm_nonneg _)
            (inv_nonneg.mpr a.lowerPositive.le)
          have hcast : (u : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr hux.le
          have hcast' : (u : ℝ) + 1 ≤ (x : ℝ) + 1 := by linarith
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hcast' _)
            (pow_nonneg (inv_nonneg.mpr a.lowerPositive.le) _)
        _ ≤ _ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ]
          have hl : 0 ≤ a.lower⁻¹ := inv_nonneg.mpr a.lowerPositive.le
          have h : 0 ≤ a.lower⁻¹ * (a.lower⁻¹ ^ k * ((x : ℝ) + 1) ^ k) :=
            mul_nonneg hl (mul_nonneg (pow_nonneg hl _) (by positivity))
          have hp := mul_le_mul_of_nonneg_right (show (x : ℝ) ≤ (x : ℝ) + 1 by linarith) h
          linarith only [hp, show ((x : ℝ) + 1) * (a.lower⁻¹ * (a.lower⁻¹ ^ k * ((x : ℝ) + 1) ^ k)) =
            (a.lower⁻¹ ^ k * a.lower⁻¹) * (((x : ℝ) + 1) ^ k * ((x : ℝ) + 1)) by ring]
    · intro u hu
      simp [psiLeft, (Finset.mem_range.not.mp hu)]

private theorem signed_terminal_edge_sum {E : Type*} (a : Rates) {n : ℕ}
    (π : Array (n + 1) → E) (y : E) (A : Matrix (Fin (n + 1)) ℕ ℂ)
    (B : Matrix ℕ (Fin (n + 1)) ℂ)
    (hAB : ∀ i j, Summable (fun u => ‖A i u * B u j‖))
    (hH : ∀ v : W (n + 1), hatEdgeProjection a π v y = (B.submatrix v.val id).det)
    (hM : Summable (fun z : Array (n + 1) => (A.submatrix id (topRow z).val).det * gibbsWeight a z)) :
    (∑' z : Array (n + 1), if π z = y then (A.submatrix id (topRow z).val).det * gibbsWeight a z else 0) =
      (Matrix.of (fun i j : Fin (n + 1) => ∑' u, A i u * B u j)).det := by
  let m (z : Array (n + 1)) :=
    if π z = y then (A.submatrix id (topRow z).val).det * gibbsWeight a z else 0
  let e := Equiv.sigmaFiberEquiv (topRow (N := n))
  have hs : Summable m := hM.indicator {z | π z = y}
  have hs' := e.summable_iff.mpr hs
  have hinner (v : W (n + 1)) : (∑' z : {z : Array (n + 1) // topRow z = v}, m z.val) =
      (A.submatrix id v.val).det * hatEdgeProjection a π v y := by
    let w (z : Array (n + 1)) := if π z = y then hatTower a v z else 0
    have hw : Function.support w ⊆ {z | topRow z = v} := by
      intro z hz
      by_contra hne
      exact hz (by simp [w, hatTower, Ne.symm hne])
    have hval (z : {z : Array (n + 1) // topRow z = v}) :
        m z.val = (A.submatrix id v.val).det * w z.val := by
      by_cases he : π z.val = y
      · simp [m, w, he, hatTower, z.property]
      · simp [m, w, he]
    calc
      _ = (A.submatrix id v.val).det * (∑' z : {z : Array (n + 1) // topRow z = v}, w z.val) := by
        rw [← tsum_mul_left]
        exact tsum_congr hval
      _ = _ := congrArg ((A.submatrix id v.val).det * ·) (tsum_subtype_eq_of_support_subset hw)
  calc
    _ = ∑' p, m (e p) := e.tsum_eq m |>.symm
    _ = ∑' v, ∑' z : {z : Array (n + 1) // topRow z = v}, m z.val := hs'.tsum_sigma
    _ = _ := by
      simp_rw [hinner, hH]
      exact (ComplexCauchyBinet.determinant_comp A B _ (fun i j => (hAB i j).of_norm.hasSum) hAB).tsum_eq

/-- The first Cauchy–Binet contraction in (114) becomes the positive
right-edge determinant (111) after the exact weighted edge projection. -/
theorem rightSignedFormula_edgeDeterminant {a : Rates} {C : Contour} {f : ℂ → ℂ} {n : ℕ}
    (x y : W (n + 1))
    (hH : ∀ v, hatEdgeProjection a rightEdgeState v y = forwardRightHat a v y)
    (hr : ∀ z, rightSignedFormula a C f x z = (rightSignedFormula a C f x z).re)
    (hs : Summable (fun z => |(rightSignedFormula a C f x z).re|)) :
    (edgeMarginal rightEdge (fun z => (rightSignedFormula a C f x z).re) y.val : ℂ) =
      rightFormula a C f x y := by
  let A : Matrix (Fin (n + 1)) ℕ ℂ := fun i u =>
    compose (kernelPower (psiRightInv a) (n - i.val)) (toeplitz a C f) (x.val i) u
  let B : Matrix ℕ (Fin (n + 1)) ℂ := fun u j => kernelPower (psiRight a) (n - j.val) u (y.val j)
  have hentry (i j : Fin (n + 1)) : Summable (fun u => ‖A i u * B u j‖) := by
    apply summable_of_ne_finset_zero (s := Finset.range (y.val j + 1))
    intro u hu
    rw [show B u j = 0 from psiRightPower_zero_of_lower a _ u _ (by simpa [Finset.mem_range] using hu),
      mul_zero, norm_zero]
  have hM : Summable (fun z : Array (n + 1) => rightSignedFormula a C f x z) :=
    (hs.congr (fun z => by rw [hr z, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re])).of_norm
  unfold edgeMarginal
  rw [Complex.ofReal_tsum]
  change _ = (Matrix.of (fun i j : Fin (n + 1) => ∑' u, A i u * B u j)).det
  have he (z : Array (n + 1)) :
      ((if rightEdge z = y.val then (rightSignedFormula a C f x z).re else 0 : ℝ) : ℂ) =
        @ite ℂ (rightEdgeState z = y) (Classical.propDecidable _)
          ((A.submatrix id (topRow z).val).det * gibbsWeight a z) 0 := by
    have hh : rightEdgeState z = y ↔ rightEdge z = y.val := Subtype.ext_iff
    by_cases h : rightEdge z = y.val <;> simp only [hh, h, ite_true, ite_false, Complex.ofReal_zero]
    exact (hr z).symm
  simp_rw [he]
  exact signed_terminal_edge_sum a rightEdgeState y A B hentry hH hM

/-- The analogous terminal contraction on the reversed weak left chamber.
Its tail is controlled by polynomial moments of each signed terminal row. -/
theorem leftSignedFormula_edgeDeterminant {a : Rates} {C : Contour} {f : ℂ → ℂ} {n : ℕ}
    (x y : WeakW (n + 1))
    (hH : ∀ v, hatEdgeProjection a leftEdgeState v y = forwardLeftHat a v y)
    (hr : ∀ z, leftSignedFormula a C f x z = (leftSignedFormula a C f x z).re)
    (hs : Summable (fun z => |(leftSignedFormula a C f x z).re|))
    (hm : ∀ (i : Fin (n + 1)) (d : ℕ), Summable (fun u : ℕ =>
      ‖compose (kernelPower (psiLeftInv a) i.val) (toeplitz a C f) (x.val i) u‖ * (u + 1 : ℝ) ^ d)) :
    (edgeMarginal leftEdge (fun z => (leftSignedFormula a C f x z).re) y.val : ℂ) =
      leftFormula a C f x y := by
  let A : Matrix (Fin (n + 1)) ℕ ℂ := fun i u =>
    compose (kernelPower (psiLeftInv a) i.val) (toeplitz a C f) (x.val i) u
  let B : Matrix ℕ (Fin (n + 1)) ℂ := fun u j => kernelPower (psiLeft a) j.val u (y.val j)
  have hentry (i j : Fin (n + 1)) : Summable (fun u => ‖A i u * B u j‖) := by
    apply ((hm i j.val).mul_left (a.lower⁻¹ ^ j.val)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro u
    rw [norm_mul, ← mul_assoc, mul_comm (a.lower⁻¹ ^ j.val), mul_assoc]
    exact mul_le_mul_of_nonneg_left (psiLeftPower_norm_le a j.val u (y.val j)) (norm_nonneg _)
  have hM : Summable (fun z : Array (n + 1) => leftSignedFormula a C f x z) :=
    (hs.congr (fun z => by rw [hr z, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re])).of_norm
  unfold edgeMarginal
  rw [Complex.ofReal_tsum]
  change _ = (Matrix.of (fun i j : Fin (n + 1) => ∑' u, A i u * B u j)).det
  have he (z : Array (n + 1)) :
      ((if leftEdge z = y.val then (leftSignedFormula a C f x z).re else 0 : ℝ) : ℂ) =
        @ite ℂ (leftEdgeState z = y) (Classical.propDecidable _)
          ((A.submatrix id (topRow z).val).det * gibbsWeight a z) 0 := by
    have hh : leftEdgeState z = y ↔ leftEdge z = y.val := Subtype.ext_iff
    by_cases h : leftEdge z = y.val <;> simp only [hh, h, ite_true, ite_false, Complex.ofReal_zero]
    exact (hr z).symm
  simp_rw [he]
  exact signed_terminal_edge_sum a leftEdgeState y A B hentry hH hM

end InhomogeneousModels
