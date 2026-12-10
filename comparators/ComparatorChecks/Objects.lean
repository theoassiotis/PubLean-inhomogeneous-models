import InhomogeneousModels.AztecParticleInfiniteLaw
import InhomogeneousModels.BesselTheoremOrder
import InhomogeneousModels.BesselPointProcessUnique
import InhomogeneousModels.BesselKernelLimitContours

/-! Meaning-carrying definitions for the two source declarations that otherwise
need a direct import of their own proof module. These definitions are complete
and definitionally equal to the production objects used by the solutions. -/

open InhomogeneousModels MeasureTheory
open InhomogeneousModels.BesselPointProcess InhomogeneousModels.BesselKernelLimit
open InhomogeneousModels.AztecParticle
open scoped Topology

noncomputable section
namespace ComparatorChecks

/-- Decreasing rank on an occupation configuration, with zero-based indexing. -/
def orderedPoint (η : Config) (i : ℕ) : ℤ := rankedConfig i η (Fin.last i)

/-- The discrete Bessel kernel on the reference pair of concentric circles. -/
def discreteBesselKernel (σ : ℝ) (x y : ℤ) : ℂ := limitingIntegral σ 1 x y

/-- The interval symbol of the unit Bernoulli schedule. -/
def rowSymbol (s t : ℕ) (z : ℂ) : ℂ := (1 - z) ^ (t - s)

/-- The finite-horizon contour prescription for the unit Bernoulli schedule. -/
def rowContours (a : Rates) (h : ℕ) (C I : Contour) : Prop :=
  CorrelationContours a C I (if h = 0 then ∅ else {1}) ∅

/-- Stochasticity, ordered histories and distinct-site correlations for one
sheared row under the joint cover law. -/
def CoverRowConclusions (a : Rates) (μ : Measure CoverTrajectory)
    (h : ℕ) (C I : Contour) (n : ℕ) : Prop :=
  (∀ s t, s ≤ t → t ≤ h → Stochastic (fun x y : W (n+1) =>
    rowTransition a C (rowSymbol s t) x y)) ∧
  (∀ (m : ℕ) (times : Fin (m+1) → ℕ) (states : Fin (m+1) → W (n+1)),
    StrictMono times → (∀ i, times i ≤ h) →
    ((μ {d | ∀ i, coverRowPath n d (times i) = states i}).toReal : ℂ) =
      finiteHistoryWeight (fun s t => rowTransition a C (rowSymbol s t))
        (packedRow (n+1)) times states) ∧
  (∀ (m : ℕ) (sites : Fin (m+1) → ℕ × ℕ), Function.Injective sites →
    (∀ i, (sites i).1 ≤ h) →
    ((μ {d | ∀ i, ∃ j : Fin (n+1), (coverRowPath n d (sites i).1).val j =
      (sites i).2}).toReal : ℂ) =
      Matrix.det (fun i j => rowKernel a C I rowSymbol (n+1) (sites i) (sites j)))

end ComparatorChecks
