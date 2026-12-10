module

public import InhomogeneousModels.BesselPointProcessWindow
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! An actual limiting centered configuration probability. Compactness of
`ℤ → Bool` supplies a weak ultrafilter limit; the independently proved finite
inclusion--exclusion limits identify every finite Boolean cylinder. This
constructs the law without an assumed projective extension or DPP existence. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter Set MeasureTheory
namespace InhomogeneousModels
namespace BesselPointProcess
open BesselKernelLimit BesselRateLimit

def prelimitProbability (a : Rates) (ζ : ℝ) (hζ : 0 ≤ ζ) (n : ℕ) : ProbabilityMeasure Config :=
  (prelimitLaw a ζ hζ n).toProbabilityMeasure

/-- A compact weak limit of actual finite-particle laws along an ultrafilter
refining n→∞. Finite cylinder convergence below makes its marginals explicit. -/
def limitProbability (a : Rates) (ζ : ℝ) (hζ : 0 ≤ ζ) : ProbabilityMeasure Config :=
  ((Ultrafilter.of (atTop : Filter ℕ)).map (prelimitProbability a ζ hζ)).lim

theorem limitProbability_tendsto (a : Rates) (ζ : ℝ) (hζ : 0 ≤ ζ) :
    Tendsto (prelimitProbability a ζ hζ) (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
      (𝓝 (limitProbability a ζ hζ)) := by
  change Filter.map (prelimitProbability a ζ hζ) (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) ≤
    𝓝 (((Ultrafilter.of (atTop : Filter ℕ)).map (prelimitProbability a ζ hζ)).lim)
  rw [← Ultrafilter.coe_map]
  exact Ultrafilter.le_nhds_lim _

private theorem limitProbability_pattern_ultra (a : Rates) (ζ : ℝ) (hζ : 0 ≤ ζ)
    (S F : Finset ℤ) :
    Tendsto (fun n => (prelimitLaw a ζ hζ n (pattern S F)).toReal)
      (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
      (𝓝 (((limitProbability a ζ hζ : ProbabilityMeasure Config) : Measure Config) (pattern S F)).toReal) := by
  have h := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
    (limitProbability_tendsto a ζ hζ) (pattern_isClopen S F)
  have hr := NNReal.continuous_coe.tendsto _ |>.comp h
  convert hr using 1 <;> rfl

/-- The finite Boolean cylinder law converges to the constructed probability
law whenever all finite inclusion probabilities converge. -/
theorem pattern_tendsto_of_inclusion (a : Rates) (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hinc : ∀ S : Finset ℤ, ∃ r : ℝ,
      Tendsto (fun n => (prelimitLaw a ζ hζ n (inclusion S)).toReal) atTop (𝓝 r))
    (S F : Finset ℤ) :
    Tendsto (fun n => (prelimitLaw a ζ hζ n (pattern S F)).toReal)
      atTop (𝓝 (((limitProbability a ζ hζ : ProbabilityMeasure Config) : Measure Config) (pattern S F)).toReal) := by
  obtain ⟨r, hr⟩ := pattern_limit_exists (prelimitLaw a ζ hζ) hinc S F
  have hrU := hr.mono_left (Ultrafilter.of_le atTop)
  have he := tendsto_nhds_unique hrU (limitProbability_pattern_ultra a ζ hζ S F)
  rw [← he]
  exact hr

/-- Concrete finite Boolean cylinder convergence under the exact source
hypotheses, with an actual probability law and no missing law premise. -/
theorem pattern_tendsto {a : Rates} {C I : Contour} (hCI : CorrelationContours a C I ∅ ∅)
    (ζ : ℝ) (hζ : 0 < ζ) (ā : ℝ) (hmean : Tendsto (rateMean a) atTop (𝓝 ā))
    (S F : Finset ℤ) :
    Tendsto (fun n => (prelimitLaw a ζ hζ.le n (pattern S F)).toReal)
      atTop (𝓝 (((limitProbability a ζ hζ.le : ProbabilityMeasure Config) : Measure Config) (pattern S F)).toReal) := by
  apply pattern_tendsto_of_inclusion
  intro T
  refine ⟨(limitingInclusion ζ ā T).re, ?_⟩
  have h := Complex.continuous_re.tendsto _ |>.comp (inclusion_tendsto hCI ζ hζ ā hmean T)
  convert h using 1 <;> rfl

/-- The constructed limiting law has precisely the Section 14 determinantal
inclusion probabilities, for every finite subset of ℤ. -/
theorem limitProbability_inclusion {a : Rates} {C I : Contour} (hCI : CorrelationContours a C I ∅ ∅)
    (ζ : ℝ) (hζ : 0 < ζ) (ā : ℝ) (hmean : Tendsto (rateMean a) atTop (𝓝 ā)) (S : Finset ℤ) :
    ((((limitProbability a ζ hζ.le : ProbabilityMeasure Config) : Measure Config) (inclusion S)).toReal : ℂ) =
      limitingInclusion ζ ā S := by
  have hp := pattern_tendsto hCI ζ hζ ā hmean S ∅
  simp only [pattern_empty] at hp
  have hc := Complex.continuous_ofReal.tendsto _ |>.comp hp
  exact tendsto_nhds_unique hc (inclusion_tendsto hCI ζ hζ ā hmean S)

end BesselPointProcess
end InhomogeneousModels
