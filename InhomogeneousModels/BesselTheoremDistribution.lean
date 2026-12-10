module

public import InhomogeneousModels.BesselTheoremWindow
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! The finite-window probabilities and the uniform right-tail bounds give
convergence of every event for the first finitely many particles. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Filter Set MeasureTheory

namespace InhomogeneousModels
namespace BesselPointProcess

private theorem measureReal_preimage_dist_le {Ω X : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (f g : Ω → X) (s : Set X) (D : Set Ω)
    (h : ∀ ω, ω ∉ D → f ω = g ω) :
    |ν.real (f ⁻¹' s) - ν.real (g ⁻¹' s)| ≤ ν.real D := by
  have hb {p q : Ω → X} (he : ∀ ω, ω ∉ D → p ω = q ω) :
      ν.real (p ⁻¹' s) ≤ ν.real (q ⁻¹' s) + ν.real D := by
    refine (measureReal_mono ?_ (measure_ne_top ν _)).trans (measureReal_union_le _ _)
    intro ω hω
    by_cases hd : ω ∈ D
    · exact Or.inr hd
    · left
      change q ω ∈ s
      rw [← he ω hd]
      exact hω
  have hf := hb h
  have hg := hb (fun ω hω => (h ω hω).symm)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every event for the ordered top vector has converging probability. -/
theorem actualTop_event_tendsto (a : Rates) (ζ : ℝ) (hζ : 0 ≤ ζ) (m : ℕ)
    {μ : ProbabilityMeasure Config} (hweak : Tendsto (prelimitProbability a ζ hζ) atTop (𝓝 μ))
    (s : Set (TopVector m)) :
    Tendsto (fun n => (packedContinuousPathMeasure a).real (actualTop ζ hζ m n ⁻¹' s))
      atTop (𝓝 ((μ : Measure Config).real (rankedConfig m ⁻¹' s))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R, hR⟩ := tailBound_eventually_small (ζ * a.upper) (show 0 < ε / 8 by positivity)
  let F := rankWindow m R
  let Y := topWindow m F
  let W := Y ⁻¹' s
  let c := ζ * a.upper / (R + 1 : ℝ)
  have hc : c < ε / 8 := hR
  have hW : IsClopen W := topWindow_preimage_isClopen m F s
  let p (n : ℕ) := (packedContinuousPathMeasure a).real (actualTop ζ hζ m n ⁻¹' s)
  let w (n : ℕ) := (prelimitLaw a ζ hζ n).real W
  let wLim := (μ : Measure Config).real W
  let pLim := (μ : Measure Config).real (rankedConfig m ⁻¹' s)
  have hw : Tendsto w atTop (𝓝 wLim) := clopen_real_tendsto hweak hW
  have hd (n : ℕ) (hmn : m ≤ n) : |p n - w n| ≤ c := by
    have he := measureReal_preimage_dist_le (packedContinuousPathMeasure a)
      (actualTop ζ hζ m n) (Y ∘ occupation ζ hζ n) s (occupation ζ hζ n ⁻¹' rightTail R)
      (fun ω hω => by
        have hs := actualTop_spec ζ hζ hmn ω
        exact (topWindow_eq_of_spec hs
          (topVector_mem_rankWindow hs (actualTop_lower ζ hζ hmn ω) hω)).symm)
    have hmap (E : Set Config) (hE : MeasurableSet E) :
        (packedContinuousPathMeasure a).real (occupation ζ hζ n ⁻¹' E) =
          (prelimitLaw a ζ hζ n).real E := by
      simp only [Measure.real, prelimitLaw, Measure.map_apply (occupation_measurable ζ hζ n) hE]
    have hWpre : (Y ∘ occupation ζ hζ n) ⁻¹' s = occupation ζ hζ n ⁻¹' W := rfl
    rw [hWpre, hmap W hW.isClosed.measurableSet, hmap _ (rightTail_isOpen R).measurableSet] at he
    exact he.trans (prelimit_rightTail_le a ζ hζ n R)
  have hlim : |wLim - pLim| ≤ 2 * c := by
    let D := (enoughWindow m F)ᶜ ∪ rightTail R
    have he := measureReal_preimage_dist_le (μ : Measure Config) Y (rankedConfig m) s D
      (fun η hη => by
        have henough : η ∈ enoughWindow m F := by
          by_contra hn
          exact hη (Or.inl hn)
        have htail : η ∉ rightTail R := fun hh => hη (Or.inr hh)
        exact (rankedConfig_eq_of_spec (topWindow_spec_of_enough henough htail)).symm)
    have hb := limit_badWindow_le a ζ hζ m R hweak
    have ht := limit_rightTail_le a ζ hζ R hweak
    change |wLim - pLim| ≤ 2 * c
    refine he.trans ((measureReal_union_le _ _).trans ?_)
    change (μ : Measure Config).real (enoughWindow m F)ᶜ + (μ : Measure Config).real (rightTail R) ≤ 2 * c
    change (μ : Measure Config).real (enoughWindow m F)ᶜ ≤ c at hb
    change (μ : Measure Config).real (rightTail R) ≤ c at ht
    linarith
  filter_upwards [eventually_ge_atTop m, Metric.tendsto_nhds.mp hw (ε / 2) (by positivity)] with n hn hm
  change dist (p n) pLim < ε
  rw [Real.dist_eq] at hm ⊢
  calc
    |p n - pLim| = |(p n - w n) + ((w n - wLim) + (wLim - pLim))| := by ring_nf
    _ ≤ |p n - w n| + (|w n - wLim| + |wLim - pLim|) :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ < ε := by linarith [hd n hn]

/-- Joint convergence in distribution for the first m+1 particles of the
packed pure-birth process under the time and space scaling of Theorem 2.20. -/
theorem actualTop_tendstoInDistribution (a : Rates) (ζ : ℝ) (hζ : 0 ≤ ζ) (m : ℕ)
    {μ : ProbabilityMeasure Config} (hweak : Tendsto (prelimitProbability a ζ hζ) atTop (𝓝 μ)) :
    TendstoInDistribution (fun n => actualTop ζ hζ m n) atTop (rankedConfig m)
      (fun _ : ℕ => packedContinuousPathMeasure a) (μ : Measure Config) := by
  refine ⟨fun n => (actualTop_measurable ζ hζ m n).aemeasurable,
    (rankedConfig_measurable m).aemeasurable, ?_⟩
  apply tendsto_of_forall_isClosed_limsup_real_le'
  intro s hs
  have he n : ((packedContinuousPathMeasure a).map (actualTop ζ hζ m n)).real s =
      (packedContinuousPathMeasure a).real (actualTop ζ hζ m n ⁻¹' s) := by
    simp only [Measure.real, Measure.map_apply (actualTop_measurable ζ hζ m n) hs.measurableSet]
  have hlim : ((μ : Measure Config).map (rankedConfig m)).real s =
      (μ : Measure Config).real (rankedConfig m ⁻¹' s) := by
    simp only [Measure.real, Measure.map_apply (rankedConfig_measurable m) hs.measurableSet]
  simp only [ProbabilityMeasure.coe_mk, he, hlim]
  exact (actualTop_event_tendsto a ζ hζ m hweak s).limsup_eq.le

end BesselPointProcess
end InhomogeneousModels
