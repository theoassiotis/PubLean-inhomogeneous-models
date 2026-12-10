module

public import InhomogeneousModels.BesselPointProcessConvergence

/-! A determinantal law on ℤ is uniquely determined by its finite inclusion
probabilities. In particular the Section 14 law depends only on σ=ζ ā. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter Set MeasureTheory
namespace InhomogeneousModels
namespace BesselPointProcess
open BesselKernelLimit BesselRateLimit

theorem patternSets_basis : TopologicalSpace.IsTopologicalBasis patternSets := by
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · rintro E ⟨S, F, rfl⟩
    exact (pattern_isClopen S F).isOpen
  · intro η U hη hU
    obtain ⟨E, hE, hEn, hEU⟩ := patternSets_nhds U hU η hη
    exact ⟨E, hE, mem_of_mem_nhds hEn, hEU⟩

/-- Finite inclusion--exclusion determines all Boolean cylinder masses. -/
theorem pattern_mass_eq_of_inclusion (μ ν : Measure Config) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ S : Finset ℤ, (μ (inclusion S)).toReal = (ν (inclusion S)).toReal)
    (S F : Finset ℤ) : (μ (pattern S F)).toReal = (ν (pattern S F)).toReal := by
  induction F using Finset.induction_on generalizing S with
  | empty => simpa only [pattern_empty] using h S
  | @insert x F hx ih => rw [pattern_mass_insert, pattern_mass_insert, ih S, ih (insert x S)]

/-- Probability laws on configurations are uniquely determined by their
finite inclusion probabilities. -/
theorem measure_eq_of_inclusion (μ ν : Measure Config) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ S : Finset ℤ, (μ (inclusion S)).toReal = (ν (inclusion S)).toReal) : μ = ν := by
  apply MeasureTheory.ext_of_generate_finite patternSets
    (BorelSpace.measurable_eq.trans patternSets_basis.borel_eq_generateFrom) patternSets_piSystem
  · rintro E ⟨S, F, rfl⟩
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
      (pattern_mass_eq_of_inclusion μ ν h S F)
  · simp

/-- The literal (148) contour kernel depends only on the product ζ ā. -/
theorem limitingIntegral_eq_of_sigma (ζ ā ξ b : ℝ) (hσ : ζ * ā = ξ * b) (x y : ℤ) :
    limitingIntegral ζ ā x y = limitingIntegral ξ b x y := by
  unfold limitingIntegral
  congr 1
  funext zv
  unfold limitingDensity
  rw [hσ]

/-- Two admissible rate fields with the same σ=ζ ā give the same actual
limiting probability law. No convergence of individual rates is assumed. -/
theorem limitProbability_eq_of_sigma (a b : Rates) (ζ ξ : ℝ) (hζ : 0 < ζ) (hξ : 0 < ξ)
    (ā bavg : ℝ) (ha : Tendsto (rateMean a) atTop (𝓝 ā)) (hb : Tendsto (rateMean b) atTop (𝓝 bavg))
    (hσ : ζ * ā = ξ * bavg) : limitProbability a ζ hζ.le = limitProbability b ξ hξ.le := by
  apply Subtype.ext
  change (limitProbability a ζ hζ.le : Measure Config) = (limitProbability b ξ hξ.le : Measure Config)
  apply measure_eq_of_inclusion
  intro S
  have hCa := largeCircle_correlationContours a (2 * (a.upper + 1) + 1) (by linarith)
  have hCb := largeCircle_correlationContours b (2 * (b.upper + 1) + 1) (by linarith)
  apply Complex.ofReal_injective
  rw [limitProbability_inclusion hCa ζ hζ ā ha S, limitProbability_inclusion hCb ξ hξ bavg hb S]
  unfold limitingInclusion
  congr 1
  ext i j
  exact limitingIntegral_eq_of_sigma ζ ā ξ bavg hσ i.val j.val

def unitRates : Rates where
  atSite := fun _ => 1
  boundedBelow := ⟨1, by rintro _ ⟨k, rfl⟩; exact le_rfl⟩
  boundedAbove := ⟨1, by rintro _ ⟨k, rfl⟩; exact le_rfl⟩
  lowerPositive := by norm_num [Set.range_const]

private theorem unitRates_mean : Tendsto (rateMean unitRates) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [rateMean, unitRates, hN']

/-- The discrete Bessel point-process law, defined by the Section 14 kernel
and constructed here from the homogeneous packed model. -/
def besselLaw (σ : ℝ) (hσ : 0 ≤ σ) : ProbabilityMeasure Config := limitProbability unitRates σ hσ

/-- The constructed Bessel law has the defining determinant correlations. -/
theorem besselLaw_inclusion (σ : ℝ) (hσ : 0 < σ) (S : Finset ℤ) :
    ((((besselLaw σ hσ.le : ProbabilityMeasure Config) : Measure Config) (inclusion S)).toReal : ℂ) =
      limitingInclusion σ 1 S := by
  have hC := largeCircle_correlationContours unitRates (2 * (unitRates.upper + 1) + 1) (by linarith)
  exact limitProbability_inclusion hC σ hσ 1 unitRates_mean S

/-- The law in the Bessel limit depends on the inhomogeneity only through its
Cesàro average, exactly as asserted in Theorem 2.20. -/
theorem limitProbability_eq_besselLaw (a : Rates) (ζ : ℝ) (hζ : 0 < ζ) (ā : ℝ)
    (hmean : Tendsto (rateMean a) atTop (𝓝 ā)) :
    limitProbability a ζ hζ.le = besselLaw (ζ * ā) (mul_nonneg hζ.le (rateMean_limit_pos a hmean).le) := by
  exact limitProbability_eq_of_sigma a unitRates ζ (ζ * ā) hζ
    (mul_pos hζ (rateMean_limit_pos a hmean)) ā 1 hmean unitRates_mean (by ring)

end BesselPointProcess
end InhomogeneousModels
