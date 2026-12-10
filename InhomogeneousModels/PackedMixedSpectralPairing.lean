module

public import InhomogeneousModels.PackedMixedSpectral

/-! Absolute biorthogonality, Proposition 7.7 of arXiv:2310.18055v2,
for the full finite mixed symbol (11), on every Figure 4 contour pair. -/
@[expose] public section
noncomputable section
open Set
open scoped BigOperators
namespace InhomogeneousModels

/-- The absolutely convergent Newton calculation on a ratio-controlled pair. -/
theorem packedMixed_biorthogonal_hasSum_of_ratio {a : Rates} {R : ℝ} {C I : Contour}
    {α β : List ℝ} (hC : RateContour a R C)
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (hβ : ∀ b ∈ β, 0 ≤ b) (hβR : ∀ b ∈ β, b * R ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hdist : ∀ u ∈ I.trace, ∀ w ∈ C.trace, ∀ k,
      ‖u - (a.atSite k : ℂ)‖ ≤ r * ‖w - (a.atSite k : ℂ)‖)
    (t : ℝ) (i j : ℕ) :
    Summable (fun x => ‖packedMixedPsi a C α β t (i : ℤ) x * packedMixedPhi a I α β t j x‖) ∧
      HasSum (fun x => packedMixedPsi a C α β t (i : ℤ) x * packedMixedPhi a I α β t j x)
        (delta i j : ℂ) := by
  have hf := packedSymbol_differentiableOn α β t hβ hβR
  have hinner : I.trace ⊆ C.inside := fun _ hu => hCI.2.2.2.1 (Or.inl hu)
  have hsub : I.trace ⊆ halfPlane R := fun _ hu => hC.1 (Or.inr (hinner hu))
  have hweight : ContinuousOn (fun u => (packedSymbol α β t u)⁻¹ / u ^ (j + 1)) I.trace :=
    ((hf.continuousOn.mono hsub).inv₀
      (fun u hu => packedSymbol_ne_zero_on_inner_trace hCI t hu)).div
      (continuousOn_id.pow _) (fun u hu => pow_ne_zero _ (fun he => hCI.2.2.1.1 (he ▸ hu)))
  have hfi : DifferentiableOn ℂ (fun u : ℂ => u ^ i * packedSymbol α β t u) (halfPlane R) :=
    (differentiable_id.pow i).differentiableOn.mul hf
  have h := newton_integral_hasSum hC hfi
    hinner hr hr' hdist (fun u => (packedSymbol α β t u)⁻¹ / u ^ (j + 1)) hweight
  have hI (x : ℕ) : I.integral (fun u => p a x u *
      ((packedSymbol α β t u)⁻¹ / u ^ (j + 1))) = packedMixedPhi a I α β t j x := by
    unfold packedMixedPhi
    apply congrArg I.integral
    funext u
    ring
  simp_rw [hI, ← packedMixedPsi_nat_eq_toeplitz] at h
  have hres : I.integral (fun u : ℂ => u ^ i / u ^ (j + 1)) = (delta i j : ℂ) := by
    have hpow : Differentiable ℂ (fun u : ℂ => u ^ i) := differentiable_id.pow i
    rw [I.integral_div_pow_eq_iteratedDeriv hCI.2.2.1 hpow,
      iteratedDeriv_fun_pow_zero]
    by_cases hij : i = j
    · subst j; simp [delta, Nat.factorial_ne_zero]
    · simp [delta, hij, Ne.symm hij]
  have he : I.integral (fun u => (u ^ i * packedSymbol α β t u) *
      ((packedSymbol α β t u)⁻¹ / u ^ (j + 1))) = (delta i j : ℂ) := by
    rw [← hres]
    apply I.integral_congr
    intro u hu
    have hne := packedSymbol_ne_zero_on_inner_trace hCI t hu
    field_simp
  rw [he] at h
  exact h

/-- Proposition 7.7. Every Figure 4 pair gives the literal mixed-symbol
biorthogonal families, with absolute convergence of their pairing. -/
theorem packedMixed_biorthogonal_hasSum {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (hα : ∀ b ∈ α, 0 ≤ b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (t : ℝ) (i j : ℕ) :
    Summable (fun x => ‖packedMixedPsi a C α β t (i : ℤ) x * packedMixedPhi a I α β t j x‖) ∧
      HasSum (fun x => packedMixedPsi a C α β t (i : ℤ) x * packedMixedPhi a I α β t j x)
        (delta i j : ℂ) := by
  obtain ⟨R, D, J, r, hR, hD, hβR, hDJ, hr, hr', hdist⟩ :=
    exists_packedMixed_spectral_contours a α β hα hβ
  simpa only [packedMixedPsi_nat_contour_eq hCI hDJ, packedMixedPhi_contour_eq hCI hDJ] using
    packedMixed_biorthogonal_hasSum_of_ratio hD hDJ (fun b hb => (hβ b hb).1) hβR hr hr' hdist t i j

end InhomogeneousModels
