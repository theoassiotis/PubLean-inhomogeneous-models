module

public import KM.Graphical.DualFiniteFDD

                                                                          
                                                                           
                                                                       
                                                    
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace KM.Graphical.DualPathFDD
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
open DualBackwardFDD DualInfiniteFlow

/-- Nondecreasing elapsed times corresponding to backward physical cuts. -/
def elapsed (T : ℝ≥0) {n : ℕ} (times : Fin n → ℝ≥0) : Fin n → ℝ≥0 :=
  fun i => T-times i

theorem elapsed_monotone (T : ℝ≥0) {n : ℕ} (times : Fin n → ℝ≥0)
    (ht : Antitone times) : Monotone (elapsed T times) := by
  intro i j hij
  exact tsub_le_tsub_left (ht hij) T

                                                                        
                                                                                
                                                        
theorem finite_FDD_eq_pathLaw (E : BoundedPaths.Environment) (T : ℝ≥0)
    (y : BoundedPaths.State) {n : ℕ} (times : Fin (n+1) → ℝ≥0)
    (a : Fin (n+1) → BoundedPaths.State) (hT : ∀ i, times i ≤ T) (ht : Antitone times) :
    law E.rates {ω | ∀ i, dualState E.rates (times i) T y ω = a i} =
      BoundedPaths.pathLaw E true y {ω | ∀ i, BoundedPaths.process (T-times i : ℝ≥0) ω = a i} := by
  rw [DualFiniteFDD.finite_FDD E T y times a hT ht]
  have hp := BoundedPaths.pathLaw_fdd E true y (elapsed T times) (elapsed_monotone T times ht) a
  have he : {ω : BoundedPaths.Sample | (fun i => BoundedPaths.process (elapsed T times i) ω) = a} =
      {ω | ∀ i, BoundedPaths.process (T-times i : ℝ≥0) ω = a i} := by
    ext ω
    exact funext_iff
  rw [he] at hp
  rw [hp,DetStructures.Path.fdd_delta]
  rw [ENNReal.ofReal_mul]
  · rw [ENNReal.ofReal_prod_of_nonneg]
    · congr 1
      apply Finset.prod_congr rfl
      intro i _
      congr 2
      rw [elapsed,elapsed,NNReal.coe_sub (hT _),NNReal.coe_sub (hT _),
        NNReal.coe_sub (ht i.castSucc_le_succ)]
      ring
    · intro i _
      exact (BoundedPaths.kernel_stochasticSemigroup E true).1 _
        (sub_nonneg.mpr (elapsed_monotone T times ht i.castSucc_le_succ)) _ _
  · exact (BoundedPaths.kernel_stochasticSemigroup E true).1 _ (by positivity) _ _

/-- Equality of the full finite observation measures, for arbitrary measurable
sets of killed state vectors, derived from all actual singleton FDDs. -/
theorem finite_map_eq_pathLaw (E : BoundedPaths.Environment) (T : ℝ≥0)
    (y : BoundedPaths.State) {n : ℕ} (times : Fin (n+1) → ℝ≥0)
    (hT : ∀ i, times i ≤ T) (ht : Antitone times) :
    (law E.rates).map (fun ω i => dualState E.rates (times i) T y ω) =
      (BoundedPaths.pathLaw E true y).map (fun ω i => BoundedPaths.process (T-times i : ℝ≥0) ω) := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (Measurable.of_eval (fun i => dualState_measurable _ _ _ _))
      (measurableSet_singleton a),
    Measure.map_apply (Measurable.of_eval (fun i => BoundedPaths.process_measurable _))
      (measurableSet_singleton a)]
  change law E.rates {ω | (fun i => dualState E.rates (times i) T y ω) = a} =
    BoundedPaths.pathLaw E true y {ω | (fun i => BoundedPaths.process (T-times i : ℝ≥0) ω) = a}
  simpa only [funext_iff] using finite_FDD_eq_pathLaw E T y times a hT ht

end KM.Graphical.DualPathFDD
