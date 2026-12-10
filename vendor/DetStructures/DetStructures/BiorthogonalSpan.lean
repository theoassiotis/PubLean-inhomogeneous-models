module
public import DetStructures.Convolutions

/-! The triangular relation between the virtual convolution functions and the
Phi family, source arXiv:1910.09500v3, equation (36). All coefficients here
come from the actual exponential series on the circle. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric
open scoped BigOperators
namespace DetStructures.CV

theorem contour_entire_zero (r : ℝ) (hr : 0 ≤ r) (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    contour r f = 0 := by
  unfold contour
  rw [hf.differentiableOn.diffContOnCl.circleIntegral_eq_zero hr, mul_zero]

theorem contour_p_monomial_quotient (E : Environment) (r : ℝ) (hr : 0 < r) (x m j : ℕ) :
    contour r (fun u => p E x u * u ^ m / u ^ (j + 1)) =
      if m ≤ j then (virtualConvolution E (j - m) x : ℂ) else 0 := by
  by_cases hm : m ≤ j
  · rw [ite_eq_left hm, virtualConvolution_contour E r hr]
    apply contour_congr hr.le
    intro u hu
    have hn := BO.sphere_ne_zero hr hu
    change p E x u * u ^ m / u ^ (j + 1) = p E x u / u ^ (j - m + 1)
    have he : j + 1 = m + (j - m + 1) := by omega
    rw [he, pow_add]
    field_simp
  · rw [ite_eq_right hm]
    have hj : j + 1 ≤ m := by omega
    have he : contour r (fun u => p E x u * u ^ m / u ^ (j + 1)) =
        contour r (fun u => p E x u * u ^ (m - (j + 1))) := by
      apply contour_congr hr.le
      intro u hu
      have hn := BO.sphere_ne_zero hr hu
      change p E x u * u ^ m / u ^ (j + 1) = p E x u * u ^ (m - (j + 1))
      conv_lhs => rw [show m = (m - (j + 1)) + (j + 1) by omega, pow_add]
      field_simp
    rw [he]
    exact contour_entire_zero r hr.le _ ((p_differentiable E x).mul (differentiable_id.pow _))


theorem Phi_expansion_hasSum (E : Environment) (t r : ℝ) (hr : 0 < r) (j x : ℕ) :
    HasSum (fun m : ℕ => ((t : ℂ) ^ m / (m.factorial : ℂ)) *
      (if m ≤ j then (virtualConvolution E (j - m) x : ℂ) else 0)) (BO.Phi E t r j x) := by
  let q (u : ℂ) := p E x u / u ^ (j + 1)
  have hq : ContinuousOn q (sphere (0 : ℂ) r) := by
    exact (BO.p_continuous E x).continuousOn.div (continuous_id.pow _).continuousOn
      (fun u hu => pow_ne_zero _ (BO.sphere_ne_zero hr hu))
  obtain ⟨K, hK⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hq
  let A := max K 0
  have hA : 0 ≤ A := le_max_right _ _
  let f (m : ℕ) (u : ℂ) := q u * (((t : ℂ) * u) ^ m / (m.factorial : ℂ))
  have hf (m : ℕ) : ContinuousOn (f m) (sphere (0 : ℂ) r) :=
    hq.mul (((continuous_const.mul continuous_id).pow m).div_const _).continuousOn
  have hs : Summable (fun m : ℕ => A * ((‖t‖ * r) ^ m / (m.factorial : ℝ))) :=
    (NormedSpace.expSeries_div_hasSum_exp (‖t‖ * r)).summable.mul_left A
  have hb (m : ℕ) (u : ℂ) (hu : u ∈ sphere (0 : ℂ) r) :
      ‖f m u‖ ≤ A * ((‖t‖ * r) ^ m / (m.factorial : ℝ)) := by
    have hnu : ‖u‖ = r := by simpa only [mem_sphere_iff_norm, sub_zero] using hu
    have hqa : ‖q u‖ ≤ A := (hK u hu).trans (le_max_left _ _)
    have hc : ‖((t : ℂ) * u) ^ m / (m.factorial : ℂ)‖ = (‖t‖ * r) ^ m / (m.factorial : ℝ) := by
      simp only [norm_div, norm_pow, norm_mul, Complex.norm_real, hnu, Complex.norm_natCast]
    change ‖q u * (((t : ℂ) * u) ^ m / (m.factorial : ℂ))‖ ≤ _
    rw [norm_mul, hc]
    exact mul_le_mul_of_nonneg_right hqa (by positivity)
  have hp (u : ℂ) : HasSum (fun m => f m u) (q u * Complex.exp ((t : ℂ) * u)) := by
    simpa only [← Complex.exp_eq_exp_ℂ] using
      (NormedSpace.expSeries_div_hasSum_exp ((t : ℂ) * u)).mul_left (q u)
  have hI := (Contour.hasSum_circleIntegral hr.le hf hs hb (fun u _ => hp u)).mul_left
    (2 * (Real.pi : ℂ) * I)⁻¹
  have hterm (m : ℕ) : (2 * (Real.pi : ℂ) * I)⁻¹ * (∮ u in C(0, r), f m u) =
      ((t : ℂ) ^ m / (m.factorial : ℂ)) *
        (if m ≤ j then (virtualConvolution E (j - m) x : ℂ) else 0) := by
    change contour r (f m) = _
    have he : f m = fun u => ((t : ℂ) ^ m / (m.factorial : ℂ)) *
        (p E x u * u ^ m / u ^ (j + 1)) := by
      funext u
      dsimp only [f, q]
      rw [mul_pow]
      ring
    rw [he, contour_const_mul, contour_p_monomial_quotient E r hr]
  simp only [hterm] at hI
  convert hI using 1
  unfold BO.Phi contour
  congr 2
  funext u
  dsimp only [q]
  ring


theorem Phi_eq_finite_sum (E : Environment) (t r : ℝ) (hr : 0 < r) (j x : ℕ) :
    BO.Phi E t r j x = ∑ m ∈ Finset.range (j + 1),
      ((t : ℂ) ^ m / (m.factorial : ℂ)) * (virtualConvolution E (j - m) x : ℂ) := by
  have hz (m : ℕ) (hm : m ∉ Finset.range (j + 1)) :
      ((t : ℂ) ^ m / (m.factorial : ℂ)) *
        (if m ≤ j then (virtualConvolution E (j - m) x : ℂ) else 0) = 0 := by
    have h : ¬m ≤ j := by simp only [Finset.mem_range] at hm; omega
    rw [ite_eq_right h, mul_zero]
  have he := (Phi_expansion_hasSum E t r hr j x).unique (hasSum_sum_of_ne_finset_zero hz)
  rw [he]
  apply Finset.sum_congr rfl
  intro m hm
  rw [ite_eq_left (by have := Finset.mem_range.mp hm; omega)]

def virtualFunction (E : Environment) (j : ℕ) : ℕ → ℂ := fun x => (virtualConvolution E j x : ℂ)

theorem Phi_triangular (E : Environment) (t r : ℝ) (hr : 0 < r) (j : ℕ) :
    BO.Phi E t r j = virtualFunction E j + ∑ m ∈ Finset.range j,
      ((t : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ)) • virtualFunction E (j - (m + 1)) := by
  funext x
  rw [Phi_eq_finite_sum E t r hr, Finset.sum_range_succ']
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, virtualFunction,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.sub_zero]
  ring

/-- A finite triangular change of generators preserves the span. -/
theorem triangular_span {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f g : ℕ → V) (c : ℕ → ℕ → ℂ)
    (h : ∀ j, f j = g j + ∑ m ∈ Finset.range j, c j m • g (j - (m + 1))) (n : ℕ) :
    Submodule.span ℂ (f '' Set.Iio n) = Submodule.span ℂ (g '' Set.Iio n) := by
  have hmem (S : Submodule ℂ V) : (∀ j < n, f j ∈ S) ↔ ∀ j < n, g j ∈ S := by
    constructor
    · intro hf j hj
      induction j using Nat.strong_induction_on with
      | h j ih =>
        have hs : (∑ m ∈ Finset.range j, c j m • g (j - (m + 1))) ∈ S := by
          apply S.sum_mem
          intro m hm
          have hmj : m < j := Finset.mem_range.mp hm
          exact S.smul_mem _ (ih _ (by omega) (by omega))
        have he : g j = f j - ∑ m ∈ Finset.range j, c j m • g (j - (m + 1)) := by
          rw [h j]
          exact (add_sub_cancel_right _ _).symm
        rw [he]
        exact S.sub_mem (hf j hj) hs
    · intro hg j hj
      rw [h j]
      apply S.add_mem (hg j hj)
      apply S.sum_mem
      intro m hm
      exact S.smul_mem _ (hg _ (by have := Finset.mem_range.mp hm; omega))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    apply (hmem (Submodule.span ℂ (g '' Set.Iio n))).mpr (fun k hk => Submodule.subset_span ⟨k, hk, rfl⟩) j hj
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    apply (hmem (Submodule.span ℂ (f '' Set.Iio n))).mp (fun k hk => Submodule.subset_span ⟨k, hk, rfl⟩) j hj

/-- Source (36): the first n Phi functions span exactly the actual first n
virtual convolution functions. Degree zero is included for every n. -/
theorem Phi_span_eq_virtual_span (E : Environment) (t r : ℝ) (hr : 0 < r) (n : ℕ) :
    Submodule.span ℂ ((fun j => BO.Phi E t r j) '' Set.Iio n) =
      Submodule.span ℂ (virtualFunction E '' Set.Iio n) := by
  apply triangular_span _ _ (fun _ m => (t : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ))
  exact Phi_triangular E t r hr

end DetStructures.CV
