module
public import DetStructures.Correlations.Restriction

                                                                             
                                                                          
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
open MeasureTheory
namespace DetStructures.CorrelationReduction

theorem correlations_of_finite {E : Environment} {t : ℝ} {μ : Measure InfiniteState}
    (ht : 0 ≤ t) (hμ : PackedLaw E t μ) (K : Point → Point → ℂ)
    (hfinite : ∀ (N k : ℕ), 0 < k → ∀ z : Fin k → Point,
      Function.Injective z → (∀ i, (z i).1.val ≤ N) →
      ((∑' a : State N, if ∀ i, finiteOccupied a (z i) then
          pushBlock E N t (packed N) a else 0 : ℝ) : ℂ) =
        Matrix.det (fun i j => K (z i) (z j))) :
    Correlations μ K := by
  intro k hk z hinj
  let N := ∑ i, (z i).1.val
  have hz (i : Fin k) : (z i).1.val ≤ N :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (z j).1.val) (Finset.mem_univ i)
  rw [packedLaw_event_eq_tsum ht hμ z hz]
  exact hfinite N k hk z hinj hz

end DetStructures.CorrelationReduction
