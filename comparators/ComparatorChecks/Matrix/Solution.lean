import InhomogeneousModels.BlockToeplitzRHPProblem
import InhomogeneousModels.BlockToeplitzRHPReproduction
import InhomogeneousModels.BlockToeplitzBridgeKernelCorrelation
import InhomogeneousModels.BlockToeplitzBridgeKernelIntegral
open InhomogeneousModels
open InhomogeneousModels.BlockToeplitz
open InhomogeneousModels.BlockToeplitzBridge
open InhomogeneousModels.BlockToeplitzRHP
open MeasureTheory Set Metric
attribute [local instance] Classical.propDecidable
noncomputable section
namespace ComparatorChecks.BlockBridge

/-- Theorem 13.4 for the corrected circular matrix Riemann–Hilbert problem. -/
theorem theorem134
    {a : Rates} {R : ℝ} {b : ℂ} {radius : ℝ}
    (hr : 0 < radius) (hR : a.spread < R)
    (hC : RateContour a R (circleContour b radius hr))
    {d : ℕ} [NeZero d] {f : ℕ → Symbol d}
    (N M m : ℕ) (hN : 0 < N)
    (hf : HolomorphicPrefix R f (m+1))
    (hp : Positivity a (circleContour b radius hr) f N M m) :
    let C := circleContour b radius hr
    ∃ Y : ℂ → BlockMatrix d, IsCircleRHPSolution a f N M m b radius Y ∧
      (∀ X : ℂ → BlockMatrix d, IsCircleRHPSolution a f N M m b radius X →
        EqOn X Y (sphere b radius)ᶜ) ∧
      (∀ {w z : ℂ}, w ∉ sphere b radius → z ≠ w →
        BlockToeplitzPolynomial.reproducingKernel a C f N M m w z =
          (z-w)⁻¹ • ((lowerRowSelector d * (Y w)⁻¹) * (Y z * upperSelector d))) ∧
      ∀ (k : ℕ) (t : Fin k → Fin (m+1)) (x : Fin k → ℕ) (j : Fin k → Fin d),
        Function.Injective (fun u => (t u, x u*d+(j u).val)) →
        ((law a C f N M m
          {h : History (d*N) m | ∀ u, ∃ p : Fin (d*N),
            (h (t u)).val p = x u*d+(j u).val}).toReal : ℂ) =
          Matrix.det (Matrix.of (fun u v =>
            (if t v < t u then (a.atSite (x u) : ℂ)⁻¹ * C.integral (fun z =>
              p a (x v) z / p a (x u+1) z *
                intervalSymbol f ((t v).val+1) ((t u).val+1) z (j v) (j u)) else 0) -
            (a.atSite (x u) : ℂ)⁻¹ * C.integral (fun w => C.integral (fun z =>
              (intervalSymbol f ((t v).val+1) (m+2) w *
                BlockToeplitzPolynomial.reproducingKernel a C f N M m w z *
                intervalSymbol f 0 ((t u).val+1) z) (j v) (j u) *
                (p a (x v) w/(p a (M+N) w * p a (x u+1) z)))))) := by
  let C := circleContour b radius hr
  let Y := solutionMatrix a C f N M m
  have hG := gram_det_ne_zero hp
  refine ⟨Y, solutionMatrix_isRHPSolution hr hC N M m hN hf hG, ?_, ?_, ?_⟩
  · exact fun _ hX => solutionMatrix_unique hr hC N M m hN hf hG hX
  · exact fun hw hz => reproducingKernel_eq_rhp hr hC N M m hN hf hG hw hz
  · intro k t x j hsites
    rw [show {h : History (d*N) m | ∀ u, ∃ p : Fin (d*N),
      (h (t u)).val p = x u*d+(j u).val} =
      occupationEvent (fun u => (t u, x u*d+(j u).val)) from rfl]
    rw [source_correlations hR hC N M m hf hp _ hsites]
    congr 1
    ext u v
    exact sourceKernel_eq_blockIntegralKernel hC N M m hf (t u) (t v) (x u) (x v) (j v) (j u)

end ComparatorChecks.BlockBridge
