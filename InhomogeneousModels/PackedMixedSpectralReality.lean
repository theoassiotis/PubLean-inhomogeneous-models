module

public import InhomogeneousModels.PackedMixedSpectralSpan
public import InhomogeneousModels.PackedMixedSpectralIterated
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! Reality of the actual reciprocal mixed-symbol coefficients and Φ basis. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels

private theorem iteratedDeriv_conj_symmetric (f : ℂ → ℂ)
    (hf : ∀ z, (starRingEnd ℂ) (f ((starRingEnd ℂ) z)) = f z) (j : ℕ) :
    ∀ z, (starRingEnd ℂ) (iteratedDeriv j f ((starRingEnd ℂ) z)) = iteratedDeriv j f z := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    have he : (starRingEnd ℂ) ∘ iteratedDeriv j f ∘ (starRingEnd ℂ) = iteratedDeriv j f := funext ih
    have hd := deriv_conj_conj (f := iteratedDeriv j f)
    rw [he] at hd
    intro z
    simpa only [Function.comp_apply, iteratedDeriv_succ] using (congrFun hd z).symm

/-- The full finite mixed symbol respects complex conjugation. -/
theorem packedSymbol_conj (α β : List ℝ) (t : ℝ) (z : ℂ) :
    (starRingEnd ℂ) (packedSymbol α β t ((starRingEnd ℂ) z)) = packedSymbol α β t z := by
  simp [packedSymbol, bernoulliSymbol, geometricSymbol, birthSymbol, map_list_prod, Function.comp_def,
    ← Complex.exp_conj]

/-- The inverse-symbol Taylor coefficients used by the mixed Φ basis are real. -/
theorem packedMixedInverseCoeff_conj (α β : List ℝ) (t : ℝ) (j : ℕ) :
    (starRingEnd ℂ) (packedMixedInverseCoeff α β t j) = packedMixedInverseCoeff α β t j := by
  have h := iteratedDeriv_conj_symmetric (fun u => (packedSymbol α β t u)⁻¹)
    (fun z => by simp only [map_inv₀, packedSymbol_conj]) j 0
  simpa [packedMixedInverseCoeff] using
    congrArg (fun z : ℂ => z / (j.factorial : ℂ)) h

/-- Reality of the literal inner mixed contour formula, on every Figure 4 pair. -/
theorem packedMixedPhi_conj {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (t : ℝ) (j x : ℕ) : (starRingEnd ℂ) (packedMixedPhi a I α β t j x) = packedMixedPhi a I α β t j x := by
  rw [packedMixedPhi_eq_virtual_convolution hCI, map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [map_mul, packedMixedInverseCoeff_conj, Complex.conj_ofReal]

/-- Exact real-valued companion of the source Φ integral. -/
theorem packedMixedPhi_ofReal_re {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β}) (t : ℝ) (j x : ℕ) :
    ((packedMixedPhi a I α β t j x).re : ℂ) = packedMixedPhi a I α β t j x :=
  Complex.conj_eq_iff_re.mp (packedMixedPhi_conj hCI t j x)

/-- Negative Ψ degrees inherit reality from the degree-zero terminal family
through the checked iterated spatial propagation. -/
theorem packedMixedPsi_neg_ofReal_re {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (hα : ∀ b ∈ α, 0 ≤ b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (t : ℝ) (hzero : ∀ x, ((packedMixedPsi a C α β t 0 x).re : ℂ) =
      packedMixedPsi a C α β t 0 x) (j x : ℕ) :
    ((packedMixedPsi a C α β t (-(j : ℤ)) x).re : ℂ) =
      packedMixedPsi a C α β t (-(j : ℤ)) x := by
  apply Complex.conj_eq_iff_re.mp
  have h := (packedMixedPsi_spatial_hasSum hCI hα hβ t 0 j x).2.tsum_eq
  simp only [Nat.cast_zero, zero_sub] at h
  rw [← h, Complex.conj_tsum]
  apply tsum_congr
  intro y
  rw [map_mul, Complex.conj_ofReal]
  rw [Complex.conj_eq_iff_re.mpr (hzero y)]

/-- The real endpoint families retain the absolutely convergent exact pairing. -/
theorem packedMixed_biorthogonal_re_hasSum {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (hα : ∀ b ∈ α, 0 ≤ b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (t : ℝ) (i j : ℕ) :
    Summable (fun x => ‖(packedMixedPsi a C α β t (i : ℤ) x).re *
      (packedMixedPhi a I α β t j x).re‖) ∧
    HasSum (fun x => (packedMixedPsi a C α β t (i : ℤ) x).re *
      (packedMixedPhi a I α β t j x).re) (delta i j : ℝ) := by
  have h := Complex.hasSum_re (packedMixed_biorthogonal_hasSum hCI hα hβ t i j).2
  have hφ (x : ℕ) : (packedMixedPhi a I α β t j x).im = 0 :=
    Complex.conj_eq_iff_im.mp (packedMixedPhi_conj hCI t j x)
  have hd : (delta i j : ℂ).re = (delta i j : ℝ) := by
    by_cases hij : i = j <;> simp [delta, hij]
  rw [hd] at h
  have hs : HasSum (fun x => (packedMixedPsi a C α β t (i : ℤ) x).re *
      (packedMixedPhi a I α β t j x).re) (delta i j : ℝ) := by
    simpa only [Complex.mul_re, hφ, mul_zero, sub_zero] using h
  exact ⟨hs.summable.norm, hs⟩

/-- The finite inverse-symbol/virtual convolution in real coordinates. -/
theorem packedMixedPhi_re_eq_virtual_convolution {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β}) (t : ℝ) (j x : ℕ) :
    (packedMixedPhi a I α β t j x).re = ∑ m ∈ Finset.range (j + 1),
      (packedMixedInverseCoeff α β t m).re *
        DetStructures.CV.virtualConvolution a.toDetEnvironment (j - m) x := by
  rw [packedMixedPhi_eq_virtual_convolution hCI]
  change Complex.reCLM (∑ m ∈ Finset.range (j + 1),
    packedMixedInverseCoeff α β t m *
      (DetStructures.CV.virtualConvolution a.toDetEnvironment (j - m) x : ℂ)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  change (_ * (_ : ℂ)).re = _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

end InhomogeneousModels
