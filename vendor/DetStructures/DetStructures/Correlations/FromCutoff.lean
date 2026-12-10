module
public import DetStructures.Correlations
public import DetStructures.Correlations.Limit

/-! Combined finite-cutoff and finite-restriction reduction for the exact
infinite correlation statement. The finite determinant identities remain
explicit inputs to this reduction. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter MeasureTheory
namespace DetStructures.CorrelationReduction

theorem correlations_of_cutoff {E : Environment} {t : ℝ} {μ : Measure InfiniteState}
    (ht : 0 ≤ t) (hμ : PackedLaw E t μ)
    (Kcut : ℕ → ℕ → Point → Point → ℂ) (K : Point → Point → ℂ)
    (hfinite : ∀ (N k : ℕ), 0 < k → ∀ z : Fin k → Point,
      Function.Injective z → (∀ i, (z i).1.val ≤ N) → ∀ B,
      0 < cutoffMass (pushBlock E N t (packed N)) B →
      (cutoffProbability (pushBlock E N t (packed N))
          (fun a => ∀ i, finiteOccupied a (z i)) B : ℂ) =
        Matrix.det (fun i j => Kcut N B (z i) (z j)))
    (hlim : ∀ N u v, u.1.val ≤ N → v.1.val ≤ N →
      Tendsto (fun B => Kcut N B u v) atTop (𝓝 (K u v))) :
    Correlations μ K := by
  apply correlations_of_finite ht hμ K
  intro N k hk z hinj hz
  have hw := pushBlock_countingProbability E N t ht (packed N)
  apply finite_correlation_of_cutoff hw z (Kcut N) K
  · filter_upwards [cutoffMass_eventually_pos hw] with B hB
    exact hfinite N k hk z hinj hz B hB
  · intro i j
    exact hlim N (z i) (z j) (hz i) (hz j)

end DetStructures.CorrelationReduction
