module
public import DetStructures.Correlations.Restriction

/-! Occupancy probabilities above are sums in the genuine HasSum sense. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
namespace DetStructures.CorrelationReduction

theorem countingProbability_event_summable {α : Type*} {w : α → ℝ}
    (hw : CountingProbability w) (P : α → Prop) :
    Summable (fun a => if P a then w a else 0) := by
  apply Summable.of_nonneg_of_le _ _ hw.2.1
  · intro a
    split_ifs <;> first | exact hw.1 a | exact le_rfl
  · intro a
    split_ifs <;> first | exact le_rfl | exact hw.1 a

theorem packedLaw_event_hasSum {E : Environment} {t : ℝ}
    {μ : MeasureTheory.Measure InfiniteState} (ht : 0 ≤ t) (hμ : PackedLaw E t μ)
    {N k : ℕ} (z : Fin k → Point) (hz : ∀ i, (z i).1.val ≤ N) :
    HasSum (fun a : State N => if ∀ i, finiteOccupied a (z i) then
      pushBlock E N t (packed N) a else 0) (μ {ω | ∀ i, Occupied ω (z i)}).toReal := by
  rw [packedLaw_event_eq_tsum ht hμ z hz]
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ _ (pushBlock_countingProbability E N t ht (packed N)).2.1
  · intro a
    split_ifs <;> first | exact (pushBlock_countingProbability E N t ht (packed N)).1 a | exact le_rfl
  · intro a
    split_ifs <;> first | exact le_rfl | exact (pushBlock_countingProbability E N t ht (packed N)).1 a

end DetStructures.CorrelationReduction
