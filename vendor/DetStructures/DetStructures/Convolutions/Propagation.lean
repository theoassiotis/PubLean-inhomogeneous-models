module
public import DetStructures.Convolutions.Tail

/-! Lemma 3.4 for all integer degrees, with an actual absolutely convergent
HasSum. The contour is enlarged only through the checked annulus theorem;
an explicit geometric majorant justifies integration of the rational tail. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric Filter
open scoped Topology BigOperators
namespace DetStructures.CV

theorem PsiZ_tail_hasSum_large (E : Environment) (t R : ℝ) (hR : 2 * E.upper < R)
    (i : ℤ) (x : ℕ) :
    HasSum (fun j : ℕ => -(E.rate x : ℂ)⁻¹ * KA.PsiZ E t R i (x + j + 1))
      (KA.PsiZ E t R (i - 1) x) := by
  have hUR : E.upper < R := by linarith [E.upper_pos]
  have hRp : 0 < R := E.upper_pos.trans hUR
  let g (w : ℂ) := w ^ i * Complex.exp (-(t : ℂ) * w)
  have hg : ContinuousOn g (sphere (0 : ℂ) R) :=
    (continuous_id.continuousOn.zpow₀ i (fun w hw => Or.inl (BO.sphere_ne_zero hRp hw))).mul
      (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨K, hK⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hg
  let A := max K 0
  have hA : 0 ≤ A := le_max_right _ _
  let f (j : ℕ) (w : ℂ) := -(E.rate (x + j + 1) : ℂ)⁻¹ * psi E (x + j + 1) w * g w
  have hf (j : ℕ) : ContinuousOn (f j) (sphere (0 : ℂ) R) :=
    (continuousOn_const.mul (BO.psi_continuousOn E (BO.outerCircle E R hUR) _)).mul hg
  have hs := (psi_tail_majorant_summable E R hR x).mul_right A
  have hb (j : ℕ) (w : ℂ) (hw : w ∈ sphere (0 : ℂ) R) :
      ‖f j w‖ ≤ (E.lower⁻¹ * circleRatio E R ^ (x + j + 2)) * A := by
    have hga : ‖g w‖ ≤ A := (hK w hw).trans (le_max_left _ _)
    change ‖(-(E.rate (x + j + 1) : ℂ)⁻¹ * psi E (x + j + 1) w) * g w‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (by simpa only [Nat.add_assoc] using psi_weighted_norm_le E R hUR (x + j + 1) hw)
      hga (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr E.lower_pos.le)
        (pow_nonneg (circleRatio_nonneg E R hUR) _))
  have hp (w : ℂ) (hw : w ∈ sphere (0 : ℂ) R) :
      HasSum (fun j => f j w) (KA.outerFactor E t x (i - 1) w) := by
    have hh := (psi_tail_hasSum E R hR x hw).mul_right (g w)
    have hn := BO.sphere_ne_zero hRp hw
    have he : (psi E x w / w) * g w = KA.outerFactor E t x (i - 1) w := by
      dsimp only [g, KA.outerFactor]
      rw [zpow_sub₀ hn, zpow_one]
      ring
    rw [he] at hh
    exact hh
  have hI := (Contour.hasSum_circleIntegral hRp.le hf hs hb hp).mul_left
    (2 * (Real.pi : ℂ) * I)⁻¹
  have hterm (j : ℕ) : (2 * (Real.pi : ℂ) * I)⁻¹ * (∮ w in C(0, R), f j w) =
      KA.PsiZ E t R i (x + j + 1) := by
    change contour R (f j) = _
    have he : f j = fun w => -(E.rate (x + j + 1) : ℂ)⁻¹ *
        (psi E (x + j + 1) w * w ^ i * Complex.exp (-(t : ℂ) * w)) := by
      funext w
      dsimp only [f, g]
      ring
    rw [he, contour_const_mul]
    rfl
  simp only [hterm] at hI
  exact hI.mul_left (-(E.rate x : ℂ)⁻¹)

theorem phi_PsiZ_hasSum_large (E : Environment) (t R : ℝ) (hR : 2 * E.upper < R)
    (i : ℤ) (x : ℕ) :
    HasSum (fun y : ℕ => (phi E x y : ℂ) * KA.PsiZ E t R i y) (KA.PsiZ E t R (i - 1) x) := by
  let e (j : ℕ) := x + j + 1
  have he : Function.Injective e := by intro a b hab; dsimp only [e] at hab; omega
  have hz (y : ℕ) (hy : y ∉ Set.range e) : (phi E x y : ℂ) * KA.PsiZ E t R i y = 0 := by
    have hxy : ¬x < y := by
      intro h
      apply hy
      exact ⟨y - (x + 1), by dsimp only [e]; omega⟩
    simp only [phi, ite_eq_right hxy, Complex.ofReal_zero, zero_mul]
  apply (he.hasSum_iff hz).mp
  change HasSum (fun j : ℕ => (phi E x (x + j + 1) : ℂ) * KA.PsiZ E t R i (x + j + 1)) _
  simpa only [phi, show ∀ j : ℕ, x < x + j + 1 by omega, ite_true, Complex.ofReal_neg,
    Complex.ofReal_inv] using PsiZ_tail_hasSum_large E t R hR i x

/-- Actual phi propagation, for every integer degree and all real times. -/
theorem phi_PsiZ_hasSum (E : Environment) (t R : ℝ) (hR : E.upper < R) (i : ℤ) (x : ℕ) :
    HasSum (fun y : ℕ => (phi E x y : ℂ) * KA.PsiZ E t R i y) (KA.PsiZ E t R (i - 1) x) := by
  let S := R + 2 * E.upper + 1
  have hS : 2 * E.upper < S := by dsimp only [S]; linarith [E.upper_pos]
  have hUS : E.upper < S := by linarith [E.upper_pos]
  simp_rw [PsiZ_radius E t R S hR hUS]
  exact phi_PsiZ_hasSum_large E t S hS i x

/-- Absolute convergence is part of the propagation result. -/
theorem phi_PsiZ_summable_norm (E : Environment) (t R : ℝ) (hR : E.upper < R) (i : ℤ) (x : ℕ) :
    Summable (fun y : ℕ => ‖(phi E x y : ℂ) * KA.PsiZ E t R i y‖) :=
  (phi_PsiZ_hasSum E t R hR i x).summable.norm

end DetStructures.CV
