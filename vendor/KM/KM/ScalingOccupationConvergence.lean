module

public import KM.ScalingTheorem
public import KM.CompactMixedCorrelations
public import Mathlib.Topology.Instances.Matrix

                                                                            
                                                                           
                                                                               
                                                                    
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped Topology
namespace KM.ScalingLimit

/-- Entrywise convergence gives every finite determinant limit, including
repeated test points and the empty determinant. -/
theorem kernel_determinants_tendsto {R : Rates} (hL : R.lattice = .halfLine)
    (hR : PositiveRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) {r : ℝ} (hr : GoodRadius w r)
    {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) {k : ℕ} (z : Fin k → Point) :
    Tendsto (fun N : ℕ => (Matrix.of fun i j : Fin k =>
      kernel R w ((N : ℝ)*τ) r
        (shiftPoint (displacement η N) (z i))
        (shiftPoint (displacement η N) (z j))).det) atTop
      (𝓝 ((Matrix.of fun i j : Fin k => correctedKernel R w (η/τ) (z i) (z j)).det)) := by
  have hm : Tendsto (fun N : ℕ => Matrix.of fun i j : Fin k =>
      kernel R w ((N : ℝ)*τ) r
        (shiftPoint (displacement η N) (z i))
        (shiftPoint (displacement η N) (z j))) atTop
      (𝓝 (Matrix.of fun i j : Fin k => correctedKernel R w (η/τ) (z i) (z j))) := by
    apply tendsto_pi_nhds.2
    intro i
    apply tendsto_pi_nhds.2
    intro j
    exact theorem14_corrected R hL hR w hw hc r hr τ η hτ hη (z i) (z j)
  exact (continuous_id.matrix_det.continuousAt.tendsto).comp hm

/-- Every finite occupation probability of any actual scaled packed laws
converges to the determinant of the corrected limiting kernel. -/
theorem packed_correlations_tendsto {R : Rates} (hL : R.lattice = .halfLine)
    (hR : PositiveRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (hc : IsCompact w.support) {r : ℝ} (hr : GoodRadius w r)
    {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (μ : ℕ → Measure InfiniteState)
    (hμ : ∀ N : ℕ, PackedLaw R ((N : ℝ)*τ) (μ N))
    {k : ℕ} (z : Fin k → Point) (hz : Function.Injective z) :
    Tendsto (fun N : ℕ => ((μ N).real
      {a | ∀ i, Occupied a (shiftPoint (displacement η N) (z i))} : ℂ)) atTop
      (𝓝 ((Matrix.of fun i j : Fin k => correctedKernel R w (η/τ) (z i) (z j)).det)) := by
  have he (N : ℕ) := CompactMixedCorrelations.correlations hR hL hw hc ((N:ℝ)*τ)
    (mul_nonneg (Nat.cast_nonneg N) hτ.le) hr (hμ N) k
    (fun i => shiftPoint (displacement η N) (z i))
    ((shiftPoint_injective _).comp hz)
  convert kernel_determinants_tendsto hL hR hw hc hr hτ hη z using 1
  funext N
  rw [he N]
  congr 1

end KM.ScalingLimit
