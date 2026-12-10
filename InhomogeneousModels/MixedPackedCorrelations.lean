module

public import InhomogeneousModels.MixedPackedKernelLimit
public import InhomogeneousModels.MixedPackedOccupation

@[expose] public section
open scoped BigOperators Topology NNReal
open Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace InhomogeneousModels

/-- Theorem 2.9 at every finite depth, with the literal corrected equation
(10), every Figure 4 contour pair, actual packed transition masses, and all
finite injective lists of physical sites. -/
theorem packedMixed_correlations_finiteDepth {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (hα : ∀ b ∈ α, BernoulliBound a b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (t : ℝ≥0) {N k : ℕ} (sites : Fin k → FiniteArraySite (N+1))
    (hinj : Function.Injective sites) :
    ((∑' z : Array (N+1), if ∀ i, finiteArrayOccupies z (sites i) then
      packedTerminalMass a α β t z else 0 : ℝ) : ℂ) =
      Matrix.det (fun i j => packedKernel a C I (packedSymbol α β t)
        (MixedPackedLaw.arraySiteOfFiniteSite (sites i))
        (MixedPackedLaw.arraySiteOfFiniteSite (sites j))) := by
  let Ψ : Fin (N+1) → ℕ → ℝ := packedMixedTerminal a C α β t
  let G := MixedPackedKernelAlgebra.gram a C α β t N
  let F : FiniteArraySite (N+1) → Fin (N+1) → ℝ :=
    MixedPackedKernelAlgebra.propagatedMode a C α β t
  have hα' : ∀ b ∈ α, 0 ≤ b := fun b hb => (hα b hb).1
  have hs := packedMixedTerminal_weight_summable hCI hα' hβ t N
  have hg : ∀ i j, HasSum (fun x => DetStructures.CV.virtualConvolution a.toDetEnvironment i.rev.val x *
      Ψ j x) (G i j) := MixedPackedKernelAlgebra.gram_hasSum hCI hα' hβ t N
  have hf : ∀ p i, HasSum (fun x => DetStructures.CV.spatialConvolution a.toDetEnvironment
      (N-p.1.val) p.2 x * Ψ i x) (F p i) :=
    MixedPackedKernelAlgebra.propagatedMode_hasSum hCI hα' hβ t
  have hdet : G.det = 1 := MixedPackedKernelAlgebra.mixedGram_det hCI hα' hβ t N
  have htotal : (∑' z, VirtualArrayCorrelations.weight a Ψ z) = 1 := by
    rw [VirtualArrayCorrelations.total_eq_gram_det a Ψ hs G hg,hdet]
  have hweight (z : Array (N+1)) : packedTerminalMass a α β t z = VirtualArrayCorrelations.weight a Ψ z := by
    have h := packedTerminalMass_eq_normalizedWeight hCI hα hβ t z
    change (packedTerminalMass a α β t z : ℂ) =
      ((VirtualArrayCorrelations.weight a Ψ z / (∑' q, VirtualArrayCorrelations.weight a Ψ q) : ℝ) : ℂ) at h
    rw [htotal,div_one] at h
    exact Complex.ofReal_injective h
  have h := VirtualArrayCorrelations.correlations_of_scalar_inputs a Ψ hs G
    (by rw [hdet]; exact one_ne_zero) F hg hf sites hinj
  simp only [hdet,div_one] at h
  have hreal : (∑' z : Array (N+1), if ∀ i, finiteArrayOccupies z (sites i) then
      packedTerminalMass a α β t z else 0) =
      Matrix.det (fun i j => VirtualArrayCorrelations.limitKernel a G F (sites i) (sites j)) := by
    simpa only [hweight] using h
  have hc := congrArg (fun x : ℝ => (x : ℂ)) hreal
  trans ((Matrix.of (fun i j => VirtualArrayCorrelations.limitKernel a G F (sites i) (sites j))).map
    Complex.ofRealHom).det
  · exact hc.trans (Complex.ofRealHom.map_det _)
  · congr 1
    ext i j
    exact MixedPackedKernelAlgebra.limitKernel_eq_packedKernel hCI hα' hβ t (sites i) (sites j)

end InhomogeneousModels
