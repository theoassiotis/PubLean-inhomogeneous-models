module

public import InhomogeneousModels.PackedMixedSpectralPairing
public import InhomogeneousModels.RowHistory
public import DetStructures.BiorthogonalSpan

/-! The inner Taylor convolution and span in Lemma 7.8,
arXiv:2310.18055v2. The coefficients are those of the actual reciprocal
mixed symbol; no exponential-only specialization is made. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators
namespace InhomogeneousModels

/-- Taylor coefficients at zero of the reciprocal mixed symbol. -/
def packedMixedInverseCoeff (α β : List ℝ) (t : ℝ) (j : ℕ) : ℂ :=
  iteratedDeriv j (fun u => (packedSymbol α β t u)⁻¹) 0 / (j.factorial : ℂ)

@[simp] theorem packedSymbol_at_zero (α β : List ℝ) (t : ℝ) : packedSymbol α β t 0 = 1 := by
  simp [packedSymbol, bernoulliSymbol, geometricSymbol, birthSymbol]

@[simp] theorem packedMixedInverseCoeff_zero (α β : List ℝ) (t : ℝ) :
    packedMixedInverseCoeff α β t 0 = 1 := by
  simp [packedMixedInverseCoeff]

/-- The reciprocal symbol is analytic at zero, and each literal inner
contour integral computes the corresponding derivative of p_x/f. -/
theorem packedMixedPhi_taylor {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β}) (t : ℝ) :
    AnalyticAt ℂ (fun u => (packedSymbol α β t u)⁻¹) 0 ∧
      ∀ j x : ℕ, packedMixedPhi a I α β t j x =
        iteratedDeriv j (fun u => p a x u * (packedSymbol α β t u)⁻¹) 0 / (j.factorial : ℂ) := by
  obtain ⟨_, G, _, hG, _, hfac⟩ := packedSymbol_finite_poles α β t
  have hInv := I.taylor_coefficients_mul_inverseProduct hCI.2.2.1 (bernoulliPoles α)
    (bernoulliPoles_outside hCI) hG
  have heq : (fun u => (packedSymbol α β t u)⁻¹) =
      (fun u => G u * inverseProduct (bernoulliPoles α) u) := funext hfac
  refine ⟨heq ▸ hInv.1, ?_⟩
  intro j x
  have h := (I.taylor_coefficients_mul_inverseProduct hCI.2.2.1 (bernoulliPoles α)
    (bernoulliPoles_outside hCI) ((differentiable_p a x).mul hG)).2 j
  have he (u : ℂ) : p a x u * (packedSymbol α β t u)⁻¹ =
      (p a x u * G u) * inverseProduct (bernoulliPoles α) u := by rw [hfac]; ring
  simpa only [packedMixedPhi, div_eq_mul_inv, he, Pi.mul_apply] using h

/-- Finite convolution of the rate-polynomial coefficients with the actual
inverse-symbol Taylor coefficients, as in the proof of Lemma 7.8. -/
theorem packedMixedPhi_eq_terminalCoefficient {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (t : ℝ) (j x : ℕ) :
    packedMixedPhi a I α β t j x = terminalCoefficient a (packedMixedInverseCoeff α β t) j x := by
  obtain ⟨hInv, hTaylor⟩ := packedMixedPhi_taylor hCI t
  rw [hTaylor j x, iteratedDeriv_fun_mul (differentiable_p a x).contDiff.contDiffAt hInv.contDiffAt]
  simp only [iteratedDeriv_p_zero, Finset.sum_div, terminalCoefficient, packedMixedInverseCoeff]
  apply Finset.sum_congr rfl
  intro k hk
  have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hchoose : (j.choose k : ℂ) * (k.factorial : ℂ) * ((j - k).factorial : ℂ) =
      (j.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkj
  have hjfac : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hkfac : ((j - k).factorial : ℂ) ≠ 0 := by exact_mod_cast (j - k).factorial_ne_zero
  field_simp
  simp only [one_div]
  linear_combination (ratePolynomial a x).coeff k *
    iteratedDeriv (j - k) (fun u => (packedSymbol α β t u)⁻¹) 0 * hchoose

/-- Source Lemma 7.9. -/
theorem packedMixedPhi_zero {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β}) (t : ℝ) (x : ℕ) :
    packedMixedPhi a I α β t 0 x = 1 := by
  rw [packedMixedPhi_eq_terminalCoefficient hCI]
  simp only [terminalCoefficient, Nat.zero_add, Finset.sum_range_one, Nat.sub_zero,
    packedMixedInverseCoeff_zero, one_mul]
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_ratePolynomial]
  simp [p]

/-- The endpoint determinant uses the same triangular change of generators
as the source, with diagonal one. -/
theorem packedMixedPhi_det {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (t : ℝ) {n : ℕ} (x : W n) :
    (Matrix.of (fun i j : Fin n => packedMixedPhi a I α β t i.val (x.val j))).det =
      (Matrix.of (fun i j : Fin n => (ratePolynomial a (x.val j)).coeff i.val)).det := by
  simp_rw [packedMixedPhi_eq_terminalCoefficient hCI]
  exact terminalCoefficient_det a (packedMixedInverseCoeff_zero α β t) x

/-- The source virtual convolution functions are precisely the coefficients
of p_x, in the degree convention φ^(j+1)(virt,x). -/
theorem packedVirtual_eq_rate_coeff (a : Rates) (j x : ℕ) :
    (DetStructures.CV.virtualConvolution a.toDetEnvironment j x : ℂ) =
      (ratePolynomial a x).coeff j := by
  have hp (z : ℂ) : DetStructures.p a.toDetEnvironment x z = p a x z := by
    apply Finset.prod_congr rfl
    intro k hk
    change ((a.atSite k : ℂ) - z) / (a.atSite k : ℂ) = 1 - z / (a.atSite k : ℂ)
    rw [sub_div, div_self (a.atSite_ne_zero k)]
  let I := circleContour 0 1 (by norm_num)
  have hI : (0 : ℂ) ∈ I.inside := by
    rw [circleContour_inside]
    exact Metric.mem_ball_self (by norm_num)
  have hcoef : I.integral (fun u => p a x u / u ^ (j + 1)) = (ratePolynomial a x).coeff j := by
    rw [I.integral_div_pow_eq_iteratedDeriv hI (differentiable_p a x), iteratedDeriv_p_zero]
    have hjfac : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    field_simp
  rw [DetStructures.CV.virtualConvolution_contour a.toDetEnvironment 1 (by norm_num),
    ← hcoef, circleContour_integral]
  simp only [DetStructures.contour, hp, twoPiI, div_eq_mul_inv, mul_comm]

/-- The explicit finite convolution with the source virtual functions. -/
theorem packedMixedPhi_eq_virtual_convolution {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β}) (t : ℝ) (j x : ℕ) :
    packedMixedPhi a I α β t j x = ∑ m ∈ Finset.range (j + 1),
      packedMixedInverseCoeff α β t m *
        (DetStructures.CV.virtualConvolution a.toDetEnvironment (j - m) x : ℂ) := by
  rw [packedMixedPhi_eq_terminalCoefficient hCI]
  simp_rw [packedVirtual_eq_rate_coeff]
  unfold terminalCoefficient
  rw [← Finset.sum_range_reflect (fun k => packedMixedInverseCoeff α β t (j - k) *
    (ratePolynomial a x).coeff k) (j + 1)]
  apply Finset.sum_congr rfl
  intro m hm
  have hmj : m ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hmj]

private theorem packedMixedPhi_triangular {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β}) (t : ℝ) (j : ℕ) :
    packedMixedPhi a I α β t j = (fun x => (ratePolynomial a x).coeff j) +
      ∑ m ∈ Finset.range j, packedMixedInverseCoeff α β t (m + 1) •
        (fun x => (ratePolynomial a x).coeff (j - (m + 1))) := by
  funext x
  rw [packedMixedPhi_eq_terminalCoefficient hCI]
  have hreflect : terminalCoefficient a (packedMixedInverseCoeff α β t) j x =
      ∑ m ∈ Finset.range (j + 1), packedMixedInverseCoeff α β t m *
        (ratePolynomial a x).coeff (j - m) := by
    unfold terminalCoefficient
    rw [← Finset.sum_range_reflect (fun k => packedMixedInverseCoeff α β t (j - k) *
      (ratePolynomial a x).coeff k) (j + 1)]
    apply Finset.sum_congr rfl
    intro m hm
    have hmj : m ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hmj]
  rw [hreflect, Finset.sum_range_succ']
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    packedMixedInverseCoeff_zero, one_mul, Nat.sub_zero]
  ring

/-- Lemma 7.8, in the exact degree convention of the actual virtual
convolution powers. This holds for every permitted Figure 4 pair. -/
theorem packedMixedPhi_span_eq_virtual_span {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β}) (t : ℝ) (n : ℕ) :
    Submodule.span ℂ ((fun j => packedMixedPhi a I α β t j) '' Set.Iio n) =
      Submodule.span ℂ ((fun j x =>
        (DetStructures.CV.virtualConvolution a.toDetEnvironment j x : ℂ)) '' Set.Iio n) := by
  simp_rw [packedVirtual_eq_rate_coeff]
  exact DetStructures.CV.triangular_span _ _ (fun _ m => packedMixedInverseCoeff α β t (m + 1))
    (packedMixedPhi_triangular hCI t) n

end InhomogeneousModels
