module

public import InhomogeneousModels.PackedMixedSpectralPropagation
public import InhomogeneousModels.PackedSpatialContour

/-! Iterated Lemma 7.3 for the actual spatial convolution powers. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Set Filter Metric
open scoped BigOperators
namespace InhomogeneousModels

private theorem geometricPoles_outside_of_rateContour {a : Rates} {R : ℝ} {C : Contour}
    {β : List ℝ} (hC : RateContour a R C) (hβ : ∀ b ∈ β, GeometricBound a b)
    (hβR : ∀ b ∈ β, b * R ≤ 1) : ∀ z ∈ geometricPoles β, z ∈ C.outside := by
  intro z hz
  rcases List.mem_map.mp hz with ⟨b, hb, rfl⟩
  have hb' : b ∈ β ∧ b ≠ 0 := by simpa only [List.mem_filter, decide_eq_true_eq] using hb
  exact geometricPole_outside_rateContour hC
    (lt_of_le_of_ne (hβ b hb'.1).1 (Ne.symm hb'.2)) (hβR b hb'.1)

/-- Iterated propagation, including zero steps and negative output degrees,
with absolute convergence on every Figure 4 pair. -/
theorem packedMixedPsi_spatial_hasSum {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (_hα : ∀ b ∈ α, 0 ≤ b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (t : ℝ) (i k x : ℕ) :
    Summable (fun y => ‖(DetStructures.CV.spatialConvolution a.toDetEnvironment k x y : ℂ) *
      packedMixedPsi a C α β t (i : ℤ) y‖) ∧
    HasSum (fun y => (DetStructures.CV.spatialConvolution a.toDetEnvironment k x y : ℂ) *
      packedMixedPsi a C α β t (i : ℤ) y)
      (packedMixedPsi a C α β t ((i : ℤ) - (k : ℤ)) x) := by
  cases k with
  | zero =>
    have h : HasSum (fun y =>
        (DetStructures.CV.spatialConvolution a.toDetEnvironment 0 x y : ℂ) *
          packedMixedPsi a C α β t (i : ℤ) y) (packedMixedPsi a C α β t (i : ℤ) x) := by
      convert hasSum_single x (fun y hy => ?_) using 1
      · simp [DetStructures.CV.spatialConvolution, DetStructures.delta]
      · simp [DetStructures.CV.spatialConvolution, DetStructures.delta, Ne.symm hy]
    simpa only [Nat.cast_zero, sub_zero] using And.intro h.summable.norm h
  | succ k =>
    obtain ⟨R, hR, hβR⟩ := exists_packedHolomorphic a β hβ
    obtain ⟨E, D, U, r, hE, hD, hUc, hDU, h0D, h0U, hUE, hr, hr', hdist⟩ :=
      exists_nested_rateContours a R hR
    have h0E : (0 : ℂ) ∈ E.inside := hUE h0U
    have hf : DifferentiableOn ℂ (fun u : ℂ => u ^ i * packedSymbol α β t u) (halfPlane R) :=
      (differentiable_id.pow i).differentiableOn.mul
        (packedSymbol_differentiableOn α β t (fun b hb => (hβ b hb).1) hβR)
    let g (u : ℂ) := -(a.atSite x : ℂ)⁻¹ / (p a (x + 1) u * u ^ (k + 1))
    have hg : ContinuousOn g D.trace :=
      continuousOn_const.div
        ((differentiable_p a (x + 1)).continuous.continuousOn.mul (continuousOn_id.pow _))
        (fun u hu => mul_ne_zero (p_ne_zero_on_trace hD (x + 1) hu)
          (pow_ne_zero _ (fun he => h0D.1 (he ▸ hu))))
    have h := newton_integral_hasSum hE hf (hDU.trans hUE) hr hr'
      (fun u hu => hdist u (hDU hu)) g hg
    have hterm (y : ℕ) : D.integral (fun u => p a y u * g u) =
        (DetStructures.CV.spatialConvolution a.toDetEnvironment (k + 1) x y : ℂ) := by
      rw [spatialConvolution_integral hD.2 h0D, ← D.integral_const_mul]
      apply congrArg D.integral
      funext u
      dsimp [g]
      ring
    simp_rw [hterm, ← packedMixedPsi_nat_eq_toeplitz] at h
    have hvalue : D.integral (fun u => (u ^ i * packedSymbol α β t u) * g u) =
        packedMixedPsi a D α β t ((i : ℤ) - ((k + 1 : ℕ) : ℤ)) x := by
      rw [packedMixedPsi, ← D.integral_const_mul]
      apply D.integral_congr
      intro u hu
      have hu0 : u ≠ 0 := fun he => h0D.1 (he ▸ hu)
      dsimp only [g]
      rw [zpow_sub₀ hu0, zpow_natCast, zpow_natCast]
      ring
    rw [hvalue] at h
    have hCE (j : ℤ) (y : ℕ) : packedMixedPsi a C α β t j y = packedMixedPsi a E α β t j y :=
      packedMixedPsi_contour_eq_of_poles hCI.1 hE.2 hCI.2.1 h0E (geometricPoles_outside hCI)
        (geometricPoles_outside_of_rateContour hE hβ hβR) t j y
    have hDE (j : ℤ) (y : ℕ) : packedMixedPsi a D α β t j y = packedMixedPsi a E α β t j y :=
      packedMixedPsi_contour_eq_of_poles hD.2 hE.2 h0D h0E
        (geometricPoles_outside_of_rateContour hD hβ hβR)
        (geometricPoles_outside_of_rateContour hE hβ hβR) t j y
    simp_rw [hDE] at h
    simpa only [hCE, mul_comm] using h

/-- The exact real propagation used by the finite virtual-array kernel. -/
theorem packedMixedPsi_spatial_re_hasSum {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (hα : ∀ b ∈ α, 0 ≤ b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (t : ℝ) (i k x : ℕ) :
    HasSum (fun y => DetStructures.CV.spatialConvolution a.toDetEnvironment k x y *
      (packedMixedPsi a C α β t (i : ℤ) y).re)
      (packedMixedPsi a C α β t ((i : ℤ) - (k : ℤ)) x).re := by
  have h := Complex.hasSum_re (packedMixedPsi_spatial_hasSum hCI hα hβ t i k x).2
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h

end InhomogeneousModels
