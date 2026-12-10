module

public import KM.DiscreteCadlagOscillation
public import KM.PathSpace

/-! A measurable right-local extension of regular rational-time traces
on countable discrete states. Finite oscillation supplies left and right
limits. Convergence of right-time disagreement probabilities rules out
rational spikes, so the extension preserves the joint trace law. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace KM.Graphical.BlockRawTrace

open DiscreteCadlag DiscreteCadlagOscillation

variable {α : Type*} [Encodable α] [TopologicalSpace α] [DiscreteTopology α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

def encodeTrace (f : ℚ → α) : ℚ → ℕ := fun q => Encodable.encode (f q)

omit [TopologicalSpace α] [DiscreteTopology α] in
theorem measurable_encodeTrace : Measurable (encodeTrace (α := α)) :=
  Measurable.of_eval fun q =>
    (measurable_of_countable (f := Encodable.encode)).comp (measurable_pi_apply q)

/-- Reuse the natural-valued right-local decoder and use a specified state
as the default if a natural number does not decode. -/
def decodeTrace (d : α) (f : ℚ → α) : PathSpace.Space α :=
  ⟨(fun n : ℕ => (Encodable.decode n).getD d) ∘ decodeFunction (encodeTrace f),
    (decodeFunction_isCadlag _).continuous_comp
      (continuous_of_discreteTopology : Continuous (fun n : ℕ => (Encodable.decode n).getD d))⟩

omit [DiscreteTopology α] in
theorem measurable_decodeTrace (d : α) : Measurable (decodeTrace d) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro t
  exact (measurable_of_countable (f := fun n : ℕ => (Encodable.decode n).getD d)).comp
    ((DiscreteCadlagOscillation.measurable_eval t).comp
      (measurable_decodePath.comp measurable_encodeTrace))

def rationalTrace (g : PathSpace.Space α) : ℚ → α := fun q => PathSpace.eval (q : ℝ) g

omit [Encodable α] [DiscreteTopology α] [MeasurableSingletonClass α] in
theorem measurable_rationalTrace : Measurable (rationalTrace (α := α)) :=
  Measurable.of_eval fun q => PathSpace.measurable_eval q

omit [DiscreteTopology α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem decodeTrace_eval_rat (d : α) {f : ℚ → α} (hf : RegularTrace (encodeTrace f)) (q : ℚ) :
    PathSpace.eval (q : ℝ) (decodeTrace d f) = f q := by
  change (Encodable.decode (decodeFunction (encodeTrace f) (q : ℝ))).getD d = f q
  rw [decodeFunction, ite_eq_left hf, regularTrace_decode_rat hf]
  simp [encodeTrace, Encodable.encodek]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem decodeTrace_rationalTrace (d : α) (g : PathSpace.Space α) :
    decodeTrace d (rationalTrace g) = g := by
  have hg : IsCadlag (fun t : ℝ => Encodable.encode (g.val t)) :=
    g.property.continuous_comp continuous_of_discreteTopology
  have hr : RegularTrace (encodeTrace (rationalTrace g)) := cadlag_ratTrace_regular hg
  apply Subtype.ext
  funext t
  change (Encodable.decode (decodeFunction (encodeTrace (rationalTrace g)) t)).getD d = g.val t
  rw [decodeFunction, ite_eq_left hr]
  change (Encodable.decode (rightDecode (fun q : ℚ => Encodable.encode (g.val (q : ℝ))) t)).getD d = _
  rw [rightDecode_cadlag_ratTrace hg]
  simp [Encodable.encodek]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The encoded trace of any actual discrete càdlàg path has bounded
oscillation on every compact interval. -/
theorem rationalTrace_finiteOscillation (g : PathSpace.Space α) :
    FiniteOscillation (encodeTrace (rationalTrace g)) :=
  cadlag_ratTrace_finiteOscillation (g.property.continuous_comp continuous_of_discreteTopology)

/-- Pushforward to actual paths preserves the entire original trace law
whenever the explicit measurable regularity criterion holds almost surely. -/
theorem map_decodeTrace_rationalTrace (d : α) (μ : Measure (ℚ → α))
    (hμ : ∀ᵐ f ∂μ, RegularTrace (encodeTrace f)) :
    (μ.map (decodeTrace d)).map rationalTrace = μ := by
  rw [Measure.map_map measurable_rationalTrace (measurable_decodeTrace d)]
  have he : rationalTrace ∘ decodeTrace d =ᵐ[μ] id := by
    filter_upwards [hμ] with f hf
    funext q
    exact decodeTrace_eval_rat d hf q
  rw [Measure.map_congr he, Measure.map_id]

/-- Equality of rational traces determines equality of actual path laws. -/
theorem pathLaw_eq_of_rationalTrace (d : α) {μ ν : Measure (PathSpace.Space α)}
    (he : μ.map rationalTrace = ν.map rationalTrace) : μ = ν := by
  have hm (ξ : Measure (PathSpace.Space α)) : (ξ.map rationalTrace).map (decodeTrace d) = ξ := by
    rw [Measure.map_map (measurable_decodeTrace d) measurable_rationalTrace,
      show decodeTrace d ∘ rationalTrace = id from funext (decodeTrace_rationalTrace d), Measure.map_id]
  rw [← hm μ, ← hm ν, he]

private theorem measure_eventually_mem_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ → Set Ω) (hA : Tendsto (fun n => μ (A n)) atTop (𝓝 0)) :
    μ {ω | ∀ᶠ n in atTop, ω ∈ A n} = 0 := by
  have he : {ω | ∀ᶠ n in atTop, ω ∈ A n} = ⋃ N : ℕ, ⋂ n : ℕ, A (n+N) := by
    ext ω
    rw [mem_ofPred_eq, mem_iUnion, eventually_atTop]
    constructor
    · rintro ⟨N, hN⟩
      exact ⟨N, mem_iInter.2 fun n => hN _ (by omega)⟩
    · rintro ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      simpa only [Nat.sub_add_cancel hn] using mem_iInter.1 hN (n-N)
  rw [he]
  apply measure_iUnion_null
  intro N
  have h := hA.comp (tendsto_add_atTop_nat N)
  have hle : ∀ n : ℕ, μ (⋂ n : ℕ, A (n+N)) ≤ μ (A (n+N)) :=
    fun n => measure_mono (iInter_subset _ n)
  exact le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds h hle)

omit [TopologicalSpace α] [DiscreteTopology α] [MeasurableSingletonClass α] in
/-- A trace with finite oscillations and vanishing right disagreement
probabilities is almost surely the exact trace of an actual discrete
càdlàg path. The chosen sequences may depend on the rational observation. -/
theorem ae_regularTrace_of_finiteOscillation (μ : Measure (ℚ → α))
    (hfin : ∀ᵐ f ∂μ, FiniteOscillation (encodeTrace f))
    (seq : ℚ → ℕ → ℚ) (hgt : ∀ q n, q < seq q n)
    (hseq : ∀ q, Tendsto (fun n => (seq q n : ℝ)) atTop (𝓝 (q : ℝ)))
    (hprob : ∀ q, Tendsto (fun n => μ {f | f (seq q n) ≠ f q}) atTop (𝓝 0)) :
    ∀ᵐ f ∂μ, RegularTrace (encodeTrace f) := by
  have hcompat (q : ℚ) : ∀ᵐ f ∂μ, RightValue (encodeTrace f) q (encodeTrace f q) := by
    have hnot : ∀ᵐ f ∂μ, ¬ ∀ᶠ n in atTop, f (seq q n) ≠ f q := by
      apply ae_iff.mpr
      simpa only [not_not, Set.mem_ofPred_eq] using measure_eventually_mem_eq_zero μ
        (fun n => {f | f (seq q n) ≠ f q}) (hprob q)
    filter_upwards [hfin, hnot] with f hf hn
    obtain ⟨a, ha⟩ := finiteOscillation_rightValue hf (q : ℝ)
    by_cases he : a = encodeTrace f q
    · simpa only [he] using ha
    · exfalso
      apply hn
      obtain ⟨r, hqr, hr⟩ := ha
      filter_upwards [(hseq q).eventually_lt_const hqr] with n hnr heq
      have hv := hr (seq q n) (by exact_mod_cast hgt q n) (by exact_mod_cast hnr)
      exact he (by simpa only [encodeTrace, heq] using hv.symm)
  filter_upwards [hfin, ae_all_iff.2 hcompat] with f hf hc
  exact ⟨hf, hc⟩

end KM.Graphical.BlockRawTrace
