module

public import DetStructures.PackedLaw

/-! The constructed cylinder law lives almost surely on actual infinite
interlacing arrays; this is a fixed-time support statement, not a path-space claim. -/
public section
noncomputable section
open MeasureTheory
namespace DetStructures

                                                                           
                                                    
theorem packedLaw_ae_admissible {E : Environment} {t : ℝ} {μ : Measure InfiniteState}
    (hμ : PackedLaw E t μ) :
    ∀ᵐ ω ∂μ, ∀ N : ℕ, Admissible (restrict N ω) := by
  apply ae_all_iff.mpr
  intro N
  apply ae_of_ae_map (measurable_restrict N).aemeasurable
  apply ae_iff_of_countable.mpr
  intro a ha
  by_contra hbad
  apply ha
  rw [packedLaw_map_restrict hμ N a,
    pushBlock_eq_zero_of_not_admissible E N (packed N) a (packed_admissible N) hbad t,
    ENNReal.ofReal_zero]

theorem packedMeasure_ae_admissible (E : Environment) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂packedMeasure E t ht, ∀ N : ℕ, Admissible (restrict N ω) :=
  packedLaw_ae_admissible (packedMeasure_packedLaw E t ht)

end DetStructures
