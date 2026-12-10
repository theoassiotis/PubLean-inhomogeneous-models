module

public import KM.NaturalAlternatingHorizonGlobal

/-! Projectivity of the actual natural-rate paths in depth. The checked
bounded whole-prefix law is transported to the same closed horizon before
taking limits. The global equality also keeps the constant initial
extension to nonpositive times. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped ENNReal NNReal
namespace KM.NaturalAlternatingHorizon
open AlternatingProjectivity

theorem mapStates_clampPath {α β : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [TopologicalSpace β] (g : α → β) (T : ℝ≥0) (f : PathSpace.Space α) :
    mapStates g (clampPath T f) = clampPath T (mapStates g f) :=
  Subtype.ext rfl

/-- The whole bounded clamped path projects to the smaller bounded path.
The imported comparison of every bounded prefix evaluation suffices
because the extension is itself a measurable function of those evaluations. -/
theorem boundedFullLaw_map_prefix (E : BoundedPaths.Environment) {m n : ℕ} (h : m ≤ n)
    (T : ℝ≥0) (a : State n) (ha : Admissible a) :
    (BoundedAlternating.pathLaw E a).map (mapStates (restrictState h) ∘ clampSample T) =
      (BoundedAlternating.pathLaw E (restrictState h a)).map (clampSample T) := by
  let U (ω : BoundedAlternating.Sample n) (t : ℝ≥0) :=
    restrictState h (BoundedAlternating.process t ω)
  let V (ω : BoundedAlternating.Sample m) (t : ℝ≥0) :=
    BoundedAlternating.process t ω
  let extend (v : ℝ≥0 → State m) (t : ℝ) :=
    v ⟨clamp T t, clamp_nonneg T t⟩
  have hmU : Measurable U := Measurable.of_eval fun t =>
    (measurable_of_countable (restrictState h)).comp (BoundedAlternating.process_measurable t)
  have hmV : Measurable V := Measurable.of_eval fun t => BoundedAlternating.process_measurable t
  have hm : Measurable extend := Measurable.of_eval fun _ => measurable_pi_apply _
  have he : (BoundedAlternating.pathLaw E a).map U =
      (BoundedAlternating.pathLaw E (restrictState h a)).map V :=
    AlternatingGibbsHorizonPrefix.pathLaw_prefix_eval E h a ha
  have hco := congrArg (fun μ => μ.map extend) he
  change ((BoundedAlternating.pathLaw E a).map U).map extend =
    ((BoundedAlternating.pathLaw E (restrictState h a)).map V).map extend at hco
  rw [Measure.map_map hm hmU, Measure.map_map hm hmV] at hco
  apply measure_eq_of_map_val_eq
  rw [Measure.map_map measurable_subtype_coe
    ((mapStates_measurable (measurable_of_countable (restrictState h))).comp
      (clampSample_measurable T)),
    Measure.map_map measurable_subtype_coe (clampSample_measurable T)]
  exact hco

theorem law_map_prefix (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hN : NaturalHalfLine R) {m n : ℕ} (h : m ≤ n) (T : ℝ≥0)
    (a : State n) (ha : Admissible a) :
    (law R hR hL T a).map (mapStates (restrictState h)) = law R hR hL T (restrictState h a) := by
  have hm := mapStates_measurable (measurable_of_countable (restrictState h))
  ext A hA
  rw [Measure.map_apply hm hA]
  have hlarge := bounded_event_tendsto R hR hL T a
    (exhausts R hR hL hN T a ha) (hA.preimage hm)
  have hsmall := bounded_event_tendsto R hR hL T (restrictState h a)
    (exhausts R hR hL hN T (restrictState h a) (restrict_admissible h a ha)) hA
  let E (B : ℕ) := BoundedRateLocalization.environment R hR hL (B+1)
  have he (B : ℕ) :
      BoundedAlternating.pathLaw (E B) a (clampSample T ⁻¹' (mapStates (restrictState h) ⁻¹' A)) =
        BoundedAlternating.pathLaw (E B) (restrictState h a) (clampSample T ⁻¹' A) := by
    have hb := congrArg (fun μ : Measure (PathSpace.Space (State m)) => μ A)
      (boundedFullLaw_map_prefix (E B) h T a ha)
    change ((BoundedAlternating.pathLaw (E B) a).map
      (mapStates (restrictState h) ∘ clampSample T)) A =
        ((BoundedAlternating.pathLaw (E B) (restrictState h a)).map (clampSample T)) A at hb
    rwa [Measure.map_apply (hm.comp (clampSample_measurable T)) hA,
      Measure.map_apply (clampSample_measurable T) hA] at hb
  exact tendsto_nhds_unique hlarge (hsmall.congr (fun B => (he B).symm))

def prefixLive {m n : ℕ} (h : m ≤ n) (x : LiveState n) : LiveState m :=
  ⟨restrictState h x.val, restrict_admissible h x.val x.property⟩

/-- The finite-depth projection is an equality of actual whole-real
càdlàg path measures. -/
theorem globalLaw_map_prefix (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {m n : ℕ} (h : m ≤ n) (x : LiveState n) :
    (globalLaw R hR hL hN x).map (mapStates (restrictState h)) =
      globalLaw R hR hL hN (prefixLive h x) := by
  let μ := (globalLaw R hR hL hN x).map (mapStates (restrictState h))
  let ν := globalLaw R hR hL hN (prefixLive h x)
  have hm := mapStates_measurable (measurable_of_countable (restrictState h))
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr (globalLaw_probability R hR hL hN x)
  have hν : IsProbabilityMeasure ν := globalLaw_probability R hR hL hN _
  have hc (T : ℝ≥0) : μ.map (clampPath T) = ν.map (clampPath T) := by
    change ((globalLaw R hR hL hN x).map (mapStates (restrictState h))).map (clampPath T) =
      (globalLaw R hR hL hN (prefixLive h x)).map (clampPath T)
    rw [Measure.map_map (clampPath_measurable T) hm,
      show clampPath T ∘ mapStates (restrictState h) =
        mapStates (restrictState h) ∘ clampPath T from
          funext fun f => (mapStates_clampPath _ _ f).symm,
      ← Measure.map_map hm (clampPath_measurable T),
      globalLaw_map_clampPath, globalLaw_map_clampPath]
    exact law_map_prefix R hR hL hN h T x.val x.property
  have hp := AlternatingGibbsHorizon.evalLaw_eq_of_fdd μ ν
    (fun t => PathSpace.eval (α := State m) t) (fun t => PathSpace.eval (α := State m) t)
    (fun t => PathSpace.measurable_eval t) (fun t => PathSpace.measurable_eval t) (by
      intro k times ht a
      let T := times (Fin.last k)
      have he : clampPath T ⁻¹' cylinder times a = cylinder times a := by
        ext f
        change (fun j => PathSpace.eval (clamp T (times j)) f) = a ↔ _
        have htclamp (j : Fin (k+1)) : clamp T (times j) = times j :=
          clamp_eq T (times j).2 (ht (Fin.le_last j))
        simp only [htclamp, cylinder, mem_ofPred_eq]
      change μ (cylinder times a) = ν (cylinder times a)
      have hh := congrArg (fun μ' : Measure (PathSpace.Space (State m)) => μ' (cylinder times a))
        (hc T)
      simpa only [Measure.map_apply (clampPath_measurable T) (cylinder_measurable times a), he]
        using hh)
  have hμ0 : ∀ᵐ f ∂μ, ∀ t : ℝ, t ≤ 0 → PathSpace.eval t f = (prefixLive h x).val := by
    change ∀ᵐ f ∂(globalLaw R hR hL hN x).map (mapStates (restrictState h)),
      ∀ t : ℝ, t ≤ 0 → PathSpace.eval t f = (prefixLive h x).val
    rw [ae_map_iff hm.aemeasurable (nonposEvent_measurable (prefixLive h x).val)]
    filter_upwards [globalLaw_ae_nonpos R hR hL hN x] with f hf t ht
    exact congrArg (restrictState h) (hf t ht)
  have hν0 : ∀ᵐ f ∂ν, ∀ t : ℝ, t ≤ 0 → PathSpace.eval t f = (prefixLive h x).val :=
    globalLaw_ae_nonpos R hR hL hN (prefixLive h x)
  let evalNonneg (f : PathSpace.Space (State m)) (t : ℝ≥0) := PathSpace.eval t f
  let extend (v : ℝ≥0 → State m) (t : ℝ) := v ⟨max 0 t, le_max_left _ _⟩
  have hmE : Measurable evalNonneg := Measurable.of_eval fun t => PathSpace.measurable_eval t
  have hm' : Measurable extend := Measurable.of_eval fun _ => measurable_pi_apply _
  have hMaps : μ.map (extend ∘ evalNonneg) = ν.map (extend ∘ evalNonneg) := by
    rw [← Measure.map_map hm' hmE, ← Measure.map_map hm' hmE]
    exact congrArg (fun measure => measure.map extend) hp
  have hfix {μ' : Measure (PathSpace.Space (State m))}
      (hμ' : ∀ᵐ f ∂μ', ∀ t : ℝ, t ≤ 0 → PathSpace.eval t f = (prefixLive h x).val) :
      μ'.map (extend ∘ evalNonneg) = μ'.map (Subtype.val : PathSpace.Space (State m) → ℝ → State m) := by
    apply Measure.map_congr
    filter_upwards [hμ'] with f hf
    funext t
    change PathSpace.eval (max 0 t) f = PathSpace.eval t f
    by_cases ht : 0 ≤ t
    · rw [max_eq_right ht]
    · rw [max_eq_left (not_le.mp ht).le, hf 0 le_rfl, hf t (not_le.mp ht).le]
  exact measure_eq_of_map_val_eq ((hfix hμ0).symm.trans (hMaps.trans (hfix hν0)))

end KM.NaturalAlternatingHorizon
