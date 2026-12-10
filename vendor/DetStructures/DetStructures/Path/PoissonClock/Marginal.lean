module

public import DetStructures.Path.PoissonClock.Probability
public import DetStructures.Path.PoissonClock.Erlang

/-! The Poisson count mass proved for the actual exponential product clock. -/
@[expose] public section
noncomputable section
open MeasureTheory

namespace DetStructures.Path.Clock

theorem measure_count {c : ℝ} (hc : 0 < c) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    clockMeasure c {ω | count t ω = n} =
      ENNReal.ofReal (Real.exp (-c * t) * (c * t) ^ n / n.factorial) := by
  have he : {ω : Space | count t ω = n} =ᵐ[clockMeasure c]
      {ω | epoch ω n ≤ t ∧ t < epoch ω (n + 1)} := by
    filter_upwards [ae_goodClock hc] with ω hω
    exact propext (count_eq_iff hω ht n)
  rw [measure_congr he]
  exact measure_epoch_interval hc n ht

end DetStructures.Path.Clock
