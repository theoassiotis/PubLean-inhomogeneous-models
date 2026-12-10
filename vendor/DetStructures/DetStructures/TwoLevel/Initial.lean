module

public import DetStructures.Gibbs

/-! The linked initial probability in Theorem 2.20, on the exact two-level carrier. -/
public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures

theorem twoInitial_countingProbability (E : Environment) {n : ℕ}
    (μ : PMF (W (n + 1))) : CountingProbability (twoInitial E μ) := by
  let w : W n × W (n + 1) → ℝ :=
    fun p => (μ p.2).toReal * doobLink E p.2.val p.1.val
  have hw : CountingProbability w :=
    countingProbability_joint (pmf_toReal_countingProbability μ)
      (fun x => (linkFoundation E n x).2)
  have hsupp : Function.support w ⊆ {p | Interlaces p.1.val p.2.val} := by
    intro p hp
    by_contra hnot
    change ¬ Interlaces p.1.val p.2.val at hnot
    apply hp
    simp [w, doobLink, link, hnot]
  have hs : HasSum w 1 := by
    have h := hw.2.1.hasSum
    rwa [hw.2.2] at h
  have hsub : HasSum (fun q : TwoLevel n => w q.val) 1 :=
    (hasSum_subtype_iff_of_support_subset hsupp).mpr hs
  exact ⟨fun q => hw.1 q.val, hsub.summable, hsub.tsum_eq⟩

end DetStructures
