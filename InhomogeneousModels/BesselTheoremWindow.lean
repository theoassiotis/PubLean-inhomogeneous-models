module

public import InhomogeneousModels.BesselTheoremOrder
public import InhomogeneousModels.BesselPointProcessConvergence

/-! Finite windows for the top order statistics. The deterministic lower bound
and the uniform right tail control the probability of leaving a window,
both before and after the point-process limit. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped Topology BigOperators NNReal ENNReal
open Filter Set MeasureTheory

namespace InhomogeneousModels
namespace BesselPointProcess

open BesselKernelLimit

/-- At least one occupied site lies at or above the nonnegative cutoff. -/
def rightTail (R : ℕ) : Set Config :=
  {η | ∃ x : ℤ, (R : ℤ) ≤ x ∧ η x = true}

theorem rightTail_isOpen (R : ℕ) : IsOpen (rightTail R) := by
  have he : rightTail R =
      ⋃ x : ℤ, ⋃ (_h : (R : ℤ) ≤ x), {η : Config | η x = true} := by
    ext η
    simp [rightTail]
  rw [he]
  exact isOpen_iUnion (fun x => isOpen_iUnion (fun _ => (occupied_isClopen x).isOpen))

/-- The occupied sites of a finite window. -/
def occupiedWindow (F : Finset ℤ) (η : Config) : Finset ℤ :=
  F.filter (fun x => η x = true)

def cutoffConfig (F : Finset ℤ) (η : Config) : Config :=
  fun x => if x ∈ F then η x else false

def topWindow (m : ℕ) (F : Finset ℤ) (η : Config) : TopVector m :=
  rankedConfig m (cutoffConfig F η)

def enoughWindow (m : ℕ) (F : Finset ℤ) : Set Config :=
  {η | m + 1 ≤ (occupiedWindow F η).card}

/-- All properties depending only on a finite Boolean window are clopen. -/
private theorem isClopen_of_window (F : Finset ℤ) (s : Set Config)
    (h : ∀ η ξ : Config, (∀ x ∈ F, η x = ξ x) → (η ∈ s ↔ ξ ∈ s)) :
    IsClopen s := by
  let restrict (η : Config) (i : F) := η i.val
  let extend (f : F → Bool) (x : ℤ) := if hx : x ∈ F then f ⟨x, hx⟩ else false
  have he : s = restrict ⁻¹' (extend ⁻¹' s) := by
    ext η
    change η ∈ s ↔ extend (restrict η) ∈ s
    exact h η (extend (restrict η)) (fun x hx => by simp [extend, restrict, hx])
  have hc : Continuous restrict := continuous_pi (fun i => continuous_apply i.val)
  rw [he]
  exact (isClopen_discrete _).preimage hc

theorem enoughWindow_isClopen (m : ℕ) (F : Finset ℤ) : IsClopen (enoughWindow m F) := by
  apply isClopen_of_window F
  intro η ξ h
  have he : occupiedWindow F η = occupiedWindow F ξ := by
    unfold occupiedWindow
    exact Finset.filter_congr (fun x hx => by rw [h x hx])
  simp [enoughWindow, he]

theorem topWindow_preimage_isClopen (m : ℕ) (F : Finset ℤ) (s : Set (TopVector m)) :
    IsClopen (topWindow m F ⁻¹' s) := by
  apply isClopen_of_window F
  intro η ξ h
  have he : cutoffConfig F η = cutoffConfig F ξ := by
    funext x
    by_cases hx : x ∈ F
    · simp [cutoffConfig, hx, h x hx]
    · simp [cutoffConfig, hx]
  simp [topWindow, he]

/-- A top vector which lies in a window is unchanged by extracting it after
the Boolean cutoff. -/
theorem topWindow_eq_of_spec {m : ℕ} {F : Finset ℤ} {η : Config} {xs : TopVector m}
    (h : IsTopVector η xs) (hF : ∀ i, xs i ∈ F) :
    topWindow m F η = xs := by
  apply rankedConfig_eq_of_spec
  refine ⟨h.1, fun i => by simp [cutoffConfig, hF i, h.2.1 i], ?_⟩
  intro x hx hxocc
  apply h.2.2 x hx
  by_cases hmem : x ∈ F
  · simpa [cutoffConfig, hmem] using hxocc
  · simp [cutoffConfig, hmem] at hxocc

/-- The window used for the first m+1 particles. The left endpoint is supplied
by the deterministic chamber bound. The right endpoint is excluded. -/
def rankWindow (m R : ℕ) : Finset ℤ :=
  Finset.Ico (-((m + 1 : ℕ) : ℤ)) (R : ℤ)

theorem topVector_mem_rankWindow {m R : ℕ} {η : Config} {xs : TopVector m}
    (h : IsTopVector η xs) (hmin : -((m + 1 : ℕ) : ℤ) ≤ xs (Fin.last m))
    (htail : η ∉ rightTail R) (i : Fin (m + 1)) : xs i ∈ rankWindow m R := by
  apply Finset.mem_Ico.mpr
  refine ⟨hmin.trans (h.1.antitone (Fin.le_last i)), ?_⟩
  by_contra hn
  exact htail ⟨xs i, le_of_not_gt hn, h.2.1 i⟩

theorem enoughWindow_of_topVector {m : ℕ} {F : Finset ℤ} {η : Config} {xs : TopVector m}
    (h : IsTopVector η xs) (hF : ∀ i, xs i ∈ F) : η ∈ enoughWindow m F := by
  have hsubset : Finset.univ.image xs ⊆ occupiedWindow F η := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨hF i, h.2.1 i⟩
  have hcard : (Finset.univ.image xs).card = m + 1 := by
    rw [Finset.card_image_of_injective _ h.1.injective]
    simp
  change m + 1 ≤ (occupiedWindow F η).card
  rw [← hcard]
  exact Finset.card_le_card hsubset

/-- Enough occupied sites in a finite window and no points beyond its right
edge give a genuine top vector of the unrestricted configuration. -/
theorem topWindow_spec_of_enough {m R : ℕ} {η : Config}
    (he : η ∈ enoughWindow m (rankWindow m R)) (htail : η ∉ rightTail R) :
    IsTopVector η (topWindow m (rankWindow m R) η) := by
  let F := rankWindow m R
  let S := occupiedWindow F η
  have hS (x : ℤ) : cutoffConfig F η x = true ↔ x ∈ S := by
    by_cases hx : x ∈ F <;> simp [cutoffConfig, occupiedWindow, S, hx]
  obtain ⟨xs, hxs⟩ := exists_topVector_of_finite S hS he
  have hTop : topWindow m F η = xs := rankedConfig_eq_of_spec hxs
  have hpt (i : Fin (m + 1)) : xs i ∈ F ∧ η (xs i) = true :=
    Finset.mem_filter.mp ((hS _).mp (hxs.2.1 i))
  change IsTopVector η (topWindow m F η)
  rw [hTop]
  refine ⟨hxs.1, fun i => (hpt i).2, ?_⟩
  intro x hle hx
  have hxF : x ∈ F := by
    apply Finset.mem_Ico.mpr
    refine ⟨(Finset.mem_Ico.mp (hpt (Fin.last m)).1).1.trans hle, ?_⟩
    by_contra hn
    exact htail ⟨x, le_of_not_gt hn, hx⟩
  exact hxs.2.2 x hle (by simp [cutoffConfig, hxF, hx])

private theorem occupation_rightTail_event (ζ : ℝ) (hζ : 0 ≤ ζ) (n R : ℕ) :
    occupation ζ hζ n ⁻¹' rightTail R =
      {ω : Path | (R : ℤ) ≤ ((ω (shortTime ζ hζ (n + 1))).data n (Fin.last n) : ℤ) -
        (n + 1 : ℤ)} := by
  ext ω
  constructor
  · rintro ⟨x, hx, hocc⟩
    simp only [occupation, decide_eq_true_eq] at hocc
    obtain ⟨j, hj⟩ := hocc
    let v := topRow ((ω (shortTime ζ hζ (n + 1))).truncate (n + 1))
    have hv := v.property.monotone (Fin.le_last j)
    change (ω (shortTime ζ hζ (n + 1))).data n j ≤
      (ω (shortTime ζ hζ (n + 1))).data n (Fin.last n) at hv
    simp only [mem_ofPred_eq]
    omega
  · intro h
    refine ⟨((ω (shortTime ζ hζ (n + 1))).data n (Fin.last n) : ℤ) - (n + 1), h, ?_⟩
    simp only [occupation, decide_eq_true_eq]
    exact ⟨Fin.last n, rfl⟩

theorem prelimit_rightTail_le (a : Rates) (ζ : ℝ) (hζ : 0 ≤ ζ) (n R : ℕ) :
    (prelimitLaw a ζ hζ n (rightTail R)).toReal ≤ ζ * a.upper / (R + 1 : ℝ) := by
  rw [prelimitLaw, Measure.map_apply (occupation_measurable ζ hζ n) (rightTail_isOpen R).measurableSet,
    occupation_rightTail_event]
  let ξ : ℝ≥0 := Real.toNNReal ζ
  have hξ : (ξ : ℝ) = ζ := Real.coe_toNNReal _ hζ
  have ht : shortTime ζ hζ (n + 1) = ξ / (n + 1 : ℝ≥0) := by
    apply Subtype.ext
    change ζ / ((n + 1 : ℕ) : ℝ) = ((ξ / (n + 1 : ℝ≥0) : ℝ≥0) : ℝ)
    simp [hξ]
  rw [ht]
  simpa only [hξ] using packedContinuous_rightTail_le a n R ξ

theorem prelimit_badWindow_le (a : Rates) (ζ : ℝ) (hζ : 0 ≤ ζ) (m n R : ℕ)
    (hmn : m ≤ n) :
    (prelimitLaw a ζ hζ n (enoughWindow m (rankWindow m R))ᶜ).toReal ≤
      ζ * a.upper / (R + 1 : ℝ) := by
  refine le_trans ?_ (prelimit_rightTail_le a ζ hζ n R)
  simp only [prelimitLaw, Measure.map_apply (occupation_measurable ζ hζ n)
    (enoughWindow_isClopen m (rankWindow m R)).isClosed.measurableSet.compl,
    Measure.map_apply (occupation_measurable ζ hζ n) (rightTail_isOpen R).measurableSet]
  refine measureReal_mono ?_ (measure_ne_top (packedContinuousPathMeasure a) _)
  intro ω hω
  by_contra hn
  have hs := actualTop_spec ζ hζ hmn ω
  have hm := actualTop_lower ζ hζ hmn ω
  exact hω (enoughWindow_of_topVector hs (topVector_mem_rankWindow hs hm hn))

theorem clopen_real_tendsto {μn : ℕ → ProbabilityMeasure Config}
    {μ : ProbabilityMeasure Config} (hweak : Tendsto μn atTop (𝓝 μ))
    {s : Set Config} (hs : IsClopen s) :
    Tendsto (fun n => ((μn n : Measure Config) s).toReal) atTop
      (𝓝 (((μ : Measure Config) s).toReal)) := by
  exact NNReal.tendsto_coe.mpr (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hweak hs)

theorem limit_rightTail_le (a : Rates) (ζ : ℝ) (hζ : 0 ≤ ζ) (R : ℕ)
    {μ : ProbabilityMeasure Config} (hweak : Tendsto (prelimitProbability a ζ hζ) atTop (𝓝 μ)) :
    (((μ : Measure Config) (rightTail R)).toReal) ≤ ζ * a.upper / (R + 1 : ℝ) := by
  have hau := (a.atSite_pos 0).le.trans (a.le_upper 0)
  have h₀ : 0 ≤ ζ * a.upper / (R + 1 : ℝ) :=
    div_nonneg (mul_nonneg hζ hau) (by positivity)
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak (rightTail_isOpen R)
  have hu : atTop.liminf (fun n => ((prelimitProbability a ζ hζ n : Measure Config) (rightTail R))) ≤
      ENNReal.ofReal (ζ * a.upper / (R + 1 : ℝ)) := by
    apply Filter.liminf_le_of_frequently_le'
    apply Filter.Eventually.frequently
    exact Filter.Eventually.of_forall fun n => by
      have hn := prelimit_rightTail_le a ζ hζ n R
      rw [← ENNReal.ofReal_toReal (measure_ne_top ((prelimitProbability a ζ hζ n : Measure Config))
        (rightTail R))]
      exact ENNReal.ofReal_le_ofReal hn
  have hh := (ENNReal.toReal_le_toReal (measure_ne_top (μ : Measure Config) _)
    ENNReal.ofReal_ne_top).2 (h.trans hu)
  simpa only [ENNReal.toReal_ofReal h₀] using hh

theorem limit_badWindow_le (a : Rates) (ζ : ℝ) (hζ : 0 ≤ ζ) (m R : ℕ)
    {μ : ProbabilityMeasure Config} (hweak : Tendsto (prelimitProbability a ζ hζ) atTop (𝓝 μ)) :
    (((μ : Measure Config) (enoughWindow m (rankWindow m R))ᶜ).toReal) ≤ ζ * a.upper / (R + 1 : ℝ) := by
  apply le_of_tendsto
    (clopen_real_tendsto hweak (enoughWindow_isClopen m (rankWindow m R)).compl)
  exact (eventually_ge_atTop m).mono (fun n hn => prelimit_badWindow_le a ζ hζ m n R hn)

theorem tailBound_eventually_small (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, K / (R + 1 : ℝ) < ε := by
  obtain ⟨R, hR⟩ := exists_nat_gt (K / ε)
  refine ⟨R, (div_lt_iff₀ (by positivity)).2 ?_⟩
  have hn := (div_lt_iff₀ hε).mp hR
  nlinarith

/-- The limit configuration has a genuine vector of its first m+1 sites
almost surely. No separate assertion about a Bessel process on the half
line is needed. -/
theorem ae_limit_topVector (a : Rates) (ζ : ℝ) (hζ : 0 ≤ ζ) (m : ℕ)
    {μ : ProbabilityMeasure Config} (hweak : Tendsto (prelimitProbability a ζ hζ) atTop (𝓝 μ)) :
    ∀ᵐ η ∂(μ : Measure Config), IsTopVector η (rankedConfig m η) := by
  let D : Set Config := {η | ¬ IsTopVector η (rankedConfig m η)}
  have hb (R : ℕ) : (μ : Measure Config).real D ≤ 2 * (ζ * a.upper / (R + 1 : ℝ)) := by
    have hsub : D ⊆ (enoughWindow m (rankWindow m R))ᶜ ∪ rightTail R := by
      intro η hη
      by_contra hn
      have he : η ∈ enoughWindow m (rankWindow m R) := by
        by_contra he
        exact hn (Or.inl he)
      have ht : η ∉ rightTail R := fun ht => hn (Or.inr ht)
      have hv := topWindow_spec_of_enough he ht
      exact hη (rankedConfig_eq_of_spec hv ▸ hv)
    calc
      _ ≤ (μ : Measure Config).real ((enoughWindow m (rankWindow m R))ᶜ ∪ rightTail R) :=
        measureReal_mono hsub
      _ ≤ (μ : Measure Config).real (enoughWindow m (rankWindow m R))ᶜ +
          (μ : Measure Config).real (rightTail R) :=
        measureReal_union_le _ _
      _ ≤ _ := by
        have hbad := limit_badWindow_le a ζ hζ m R hweak
        have htail := limit_rightTail_le a ζ hζ R hweak
        change (μ : Measure Config).real (enoughWindow m (rankWindow m R))ᶜ ≤ _ at hbad
        change (μ : Measure Config).real (rightTail R) ≤ _ at htail
        linarith only [hbad, htail]
  have hz : (μ : Measure Config).real D = 0 := by
    by_contra hn
    have hpos : 0 < (μ : Measure Config).real D := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    obtain ⟨R, hR⟩ := tailBound_eventually_small (2 * (ζ * a.upper)) hpos
    have hR' : 2 * (ζ * a.upper / (R + 1 : ℝ)) < (μ : Measure Config).real D := by
      simpa only [mul_div_assoc] using hR
    exact (not_lt_of_ge (hb R)) hR'
  rw [ae_iff]
  exact ((ENNReal.toReal_eq_zero_iff _).1 hz).resolve_right (measure_ne_top (μ : Measure Config) _)

end BesselPointProcess
end InhomogeneousModels
