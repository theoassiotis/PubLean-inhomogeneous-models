module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Order.MonotoneConvergence

                                                                      
                                                                       
                                                                           
                                                       
                                                                            
                                                                              
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace KM.CountableKernelExhaustion

theorem tsum_iSup_of_monotone {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (K : ℕ → S → ℝ≥0∞) (hK : Monotone K) :
    (∑' y, ⨆ B : ℕ, K B y) = ⨆ B : ℕ, ∑' y, K B y := by
  simpa only [lintegral_count] using
    (lintegral_iSup (μ := Measure.count) (fun B => measurable_of_countable (K B)) hK)

theorem conservative_of_exhaustion {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (K : ℕ → S → ℝ≥0∞) (hK : Monotone K)
    (hlim : Tendsto (fun B => ∑' y, K B y) atTop (𝓝 1)) :
    (∑' y, ⨆ B : ℕ, K B y) = 1 := by
  rw [tsum_iSup_of_monotone K hK]
  exact iSup_eq_of_tendsto (fun B C hBC => ENNReal.tsum_le_tsum (hK hBC)) hlim

theorem subMarkov_of_exhaustion {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (K : ℕ → S → ℝ≥0∞) (hK : Monotone K)
    (hbound : ∀ B, ∑' y, K B y ≤ 1) :
    (∑' y, ⨆ B : ℕ, K B y) ≤ 1 := by
  rw [tsum_iSup_of_monotone K hK]
  exact iSup_le hbound

end KM.CountableKernelExhaustion
