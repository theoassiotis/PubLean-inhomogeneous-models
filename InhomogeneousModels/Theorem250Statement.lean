module

public import InhomogeneousModels.BridgeBottomPathLimitConditioned
public import InhomogeneousModels.BlockToeplitzBridgeKernelLimitFactors

                                                                      
                                            
@[expose] public section

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace InhomogeneousModels

open BridgeScalar

/-- The source limit kernel on two separated circles in the factorization
annulus. The high-index set has size `M`; the paper's time is `r.val+1`. -/
def bridgeSourceLimitKernel {A B m : ℕ} (a : Rates) (α : Fin A → ℝ) (β : Fin B → ℝ)
    (H : Finset (Fin A)) (order : Fin (m+2) ≃ Fin A ⊕ Fin B)
    (ρ σ : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ) : Sites m → Sites m → ℂ :=
  sourceLimitKernel a (sourceSteps α β order) α β H
    (circleContour 0 σ hσ) (circleContour 0 ρ hρ)

/-- Theorem 2.50 with actual conditioning of the ordered Bernoulli/geometric
schedule, and a single limiting probability law for every bottom tuple.
The polynomial inequalities express the paper's bounds also at `c=0`,
via the proved equivalence with arbitrarily small positive witnesses. -/
def Theorem250 : Prop :=
  ∀ (a : Rates) (c : ℝ) (A B m : ℕ) (α : Fin A → ℝ) (β : Fin B → ℝ)
    (H : Finset (Fin A)) (order : Fin (m+2) ≃ Fin A ⊕ Fin B),
    0 ≤ c → c < 1/3 → CoreBounds a c →
    PolynomialBounds c α β (Fin.elim0 : Fin 0 → ℝ) H →
    ∃ (η : ℝ) (ν : (N : ℕ) → ProbabilityMeasure (RawHistory (1*N) m))
      (μ : ProbabilityMeasure (Occupation m)),
      0 < η ∧ η < 1-2*c ∧
      (∀ N, (ν N : Measure (RawHistory (1*N) m)) =
        ProbabilityTheory.cond (independentHistoryLaw a (sourceSteps α β order) (1*N) m)
          (bridgeEvent (sourceSteps α β order) (1*N) H.card m)) ∧
      (∀ᵐ ω ∂(μ : Measure (Occupation m)), ∀ r : Fin (m+1),
        StrictMono (fun i : ℕ => readRank H.card r i ω) ∧
        (∀ i, readRank H.card r i ω ∈ Set.Icc i (H.card+i)) ∧
        ∀ x, ω (r,x) = true ↔ ∃ i, readRank H.card r i ω = x) ∧
      (∀ (ρ σ : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ), η < ρ → ρ < 1 → 1 < σ → σ < η⁻¹ →
        ∀ (k : ℕ) (sites : Fin (k+1) → Sites m), Function.Injective sites →
          (((μ : Measure (Occupation m))
            {ω | ∀ i, ∃ j, readRank H.card (sites i).1 j ω = (sites i).2}).toReal : ℂ) =
            Matrix.det (fun i j => bridgeSourceLimitKernel a α β H order ρ σ hρ hσ (sites i) (sites j))) ∧
      ∀ k : ℕ, Tendsto (fun N => (ν N).map (rawFiniteBottomPaths k)) atTop
        (𝓝 (μ.map (bottomPaths H.card k)))

end InhomogeneousModels
