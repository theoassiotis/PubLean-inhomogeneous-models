module

public import InhomogeneousModels.MixedPackedCorrelations

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

open MixedPackedLaw

/-- The actual mixed packed terminal law and all of its inclusion
correlations, on every pair of contours prescribed in Figure 4. -/
theorem theorem29 : Theorem29 := by
  intro a α β t hα hβ
  obtain ⟨R, D, J, r, hR, hD, hβR, hDJ, _, _, _⟩ :=
    exists_packedMixed_spectral_contours a α β (fun b hb => (hα b hb).1) hβ
  refine ⟨packedMixedMeasure a α β t hα hβ, inferInstance,
    packedMixedMeasure_cylinder a α β t hα hβ, ⟨D, J, hDJ⟩, ?_⟩
  intro C I hCI m sites hinj
  let n := occupationDepth sites
  have hdepth (i : Fin (m + 1)) : (sites i).1.val ≤ n + 1 :=
    (le_occupationDepth sites i).trans (Nat.le_succ _)
  let q := fun i => finiteSiteAtDepth (sites i) (hdepth i)
  have hq : Function.Injective q := finiteSitesAtDepth_injective sites hdepth hinj
  have hmass := packedMixedMeasure_occupation_hasSum_at_depth a α β t hα hβ sites (n + 1) hdepth
  rw [← hmass.tsum_eq]
  have h := packedMixed_correlations_finiteDepth hCI hα hβ t q hq
  simpa only [q, arraySiteOfFiniteSite_atDepth] using h

end InhomogeneousModels
