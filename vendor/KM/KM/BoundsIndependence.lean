module

public import KM.InfiniteAlternating

/-! Auxiliary uniformization bounds do not change the actual alternating
process or its source packed laws. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal
namespace KM.BoundsIndependence

theorem alternating_kernel (E F : BoundedPaths.Environment) (hR : E.rates = F.rates)
    (d : ℕ) (t : ℝ) (ht : 0 ≤ t) (a b : State d) :
    BoundedAlternating.kernel E d t a b = BoundedAlternating.kernel F d t a b := by
  have hE := AlternatingBoxComparison.kernel_eq_pushBlockMass E t ht a b
  have hF := AlternatingBoxComparison.kernel_eq_pushBlockMass F t ht a b
  rw [hR] at hE
  exact (ENNReal.ofReal_eq_ofReal_iff
    ((BoundedAlternating.kernel_stochasticSemigroup E d).1 t ht a b)
    ((BoundedAlternating.kernel_stochasticSemigroup F d).1 t ht a b)).mp (hE.trans hF.symm)

theorem fdd_eq (E F : BoundedPaths.Environment) (hR : E.rates = F.rates)
    (d n : ℕ) (times : Fin (n + 1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (n + 1) → State d) :
    DetStructures.fdd (BoundedAlternating.kernel E d) (DetStructures.delta (packed d))
      (fun j => (times j : ℝ)) a =
    DetStructures.fdd (BoundedAlternating.kernel F d) (DetStructures.delta (packed d))
      (fun j => (times j : ℝ)) a := by
  unfold DetStructures.fdd
  congr 1
  · apply tsum_congr
    intro b
    rw [alternating_kernel E F hR d _ (times 0).coe_nonneg]
  · apply Finset.prod_congr rfl
    intro j _
    exact alternating_kernel E F hR d _ (sub_nonneg.mpr (hmono (Fin.castSucc_le_succ j))) _ _

theorem processLaw_transfer (E F : BoundedPaths.Environment) (hR : E.rates = F.rates)
    {μ : Measure InfiniteArraySpace.Space} (hμ : InfiniteArraySpace.ProcessLaw E μ) :
    InfiniteArraySpace.ProcessLaw F μ := by
  refine ⟨hμ.1, ?_⟩
  intro d n times hmono a
  exact (hμ.2 d n times hmono a).trans
    (congrArg ENNReal.ofReal (fdd_eq E F hR d n times hmono a))

theorem processMeasure_eq (E F : BoundedPaths.Environment) (hR : E.rates = F.rates) :
    InfiniteAlternating.processMeasure E = InfiniteAlternating.processMeasure F :=
  InfiniteArrayUniqueness.processLaw_unique
    (processLaw_transfer E F hR (InfiniteAlternating.processMeasure_processLaw E))
    (InfiniteAlternating.processMeasure_processLaw F)

theorem fixedTimeLaw_eq (E F : BoundedPaths.Environment) (hR : E.rates = F.rates)
    (t : ℝ) (ht : 0 ≤ t) :
    InfiniteAlternating.fixedTimeLaw E t = InfiniteAlternating.fixedTimeLaw F t := by
  apply InfiniteArrayUniqueness.packedLaw_unique
    (R := F.rates) (t := t)
  · simpa only [hR] using InfiniteAlternating.fixedTimeLaw_packedLaw E t ht
  · exact InfiniteAlternating.fixedTimeLaw_packedLaw F t ht

end KM.BoundsIndependence
