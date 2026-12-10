module
public import DetStructures.DeterminantalDensity.FiniteModel.Events

/-! The actual normalized Gibbs coordinate cutoff has the canonical finite
source-point determinantal correlations. Points outside the coordinate box
are handled by zero events and zero matrix rows, not excluded by assumption. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.DeterminantalDensity.FiniteModel
open Multilevel

/-- Exact finite correlation identity for the actual model, in the source's
distinct point-list convention and with the canonical total cutoff kernel. -/
theorem cutoffProbability_eq_det (E : Environment) (t : ℝ) (ht : 0 ≤ t)
    (R : ℝ) (hR : E.upper < R) (N B : ℕ) {k : ℕ} (z : Fin k → Point)
    (hinj : Function.Injective z) (hz : ∀ i, (z i).1.val ≤ N)
    (hcut : 0 < CorrelationReduction.cutoffMass (arrayDensity E t N) B) :
    (CorrelationReduction.cutoffProbability (arrayDensity E t N)
      (fun a => ∀ i, CorrelationReduction.finiteOccupied a (z i)) B : ℂ) =
        Matrix.det (fun i j => modelCutoffKernel E t R N B (z i) (z j)) := by
  by_cases hall : ∀ i, Inside N B (z i)
  · let zs : Fin k → EynardMehta.LevelSite N B := fun i => siteOfPoint (z i) (hall i)
    have hzs : Function.Injective zs := by
      intro i j he
      exact hinj (siteOfPoint_injective (z i) (z j) (hall i) (hall j) he)
    have hc : cutoffMass E t N B ≠ 0 := by
      rw [cutoffMass_eq_reduction]
      exact hcut.ne'
    have hf := EynardMehta.virtualEnsemble_testPoints (phi E B) (virtual E B)
      (terminal E t R N B) (partition_ne_zero E t ht R hR N B hc) zs hzs
    change (∑' q : EynardMehta.VirtualChain B N,
      if ∀ i, zs i ∈ EynardMehta.chainOccupied N q then ensemble E t R N B q else 0) =
      Matrix.det (fun i j => kernel E t R N B (zs i) (zs j)) at hf
    have hsum : (∑' q : EynardMehta.VirtualChain B N,
        if ∀ i, zs i ∈ EynardMehta.chainOccupied N q then ensemble E t R N B q else 0) =
        CorrelationReduction.cutoffProbability (arrayDensity E t N)
          (fun a => ∀ i, CorrelationReduction.finiteOccupied a (z i)) B := by
      convert ensemble_event_eq_cutoffProbability E t ht R hR N B
        (fun a => ∀ i, CorrelationReduction.finiteOccupied a (z i)) using 1
      apply tsum_congr
      intro q
      have he : (∀ i, zs i ∈ EynardMehta.chainOccupied N q) ↔
          ∀ i, CorrelationReduction.finiteOccupied (chainState B N q) (z i) :=
        forall_congr' (fun i => chainOccupied_point q (z i) (hall i))
      by_cases hh : ∀ i, zs i ∈ EynardMehta.chainOccupied N q
      · simp only [ite_eq_left hh, ite_eq_left (he.mp hh)]
      · simp only [ite_eq_right hh, ite_eq_right (fun h => hh (he.mpr h))]
    have hreal := hsum.symm.trans hf
    have hm : ((Matrix.det (fun i j => kernel E t R N B (zs i) (zs j)) : ℝ) : ℂ) =
        Matrix.det (fun i j => (kernel E t R N B (zs i) (zs j) : ℂ)) :=
      RingHom.map_det Complex.ofRealHom (Matrix.of fun i j => kernel E t R N B (zs i) (zs j))
    have hmat : (fun i j => modelCutoffKernel E t R N B (z i) (z j)) =
        fun i j => (kernel E t R N B (zs i) (zs j) : ℂ) := by
      funext i j
      exact modelCutoffKernel_of_inside E t R N B (z i) (z j) (hall i) (hall j)
    rw [hmat]
    exact (congrArg (fun x : ℝ => (x : ℂ)) hreal).trans hm
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    have hx : ¬ (z i).2 < B := fun h => hi ⟨hz i, h⟩
    have hevent (a : ArrayBox N B) : ¬ ∀ j, CorrelationReduction.finiteOccupied a.val (z j) :=
      fun h => hx (finiteOccupied_coord_lt a (z i) (hz i) (h i))
    have hleft : CorrelationReduction.cutoffProbability (arrayDensity E t N)
        (fun a => ∀ j, CorrelationReduction.finiteOccupied a (z j)) B = 0 := by
      rw [cutoffProbability_eq_arraySum]
      simp only [hevent, ite_false, Finset.sum_const_zero, zero_div]
    have hdet : Matrix.det (fun i j : Fin k => modelCutoffKernel E t R N B (z i) (z j)) = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      exact modelCutoffKernel_zero_of_left E t R N B (z i) (z j) hi
    exact (congrArg (fun x : ℝ => (x : ℂ)) hleft).trans hdet.symm

end DetStructures.DeterminantalDensity.FiniteModel
