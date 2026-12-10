module

public import DetStructures.ArrayPath.Decode
public import DetStructures.ArrayPath.Finite.Decode
public import DetStructures.ArrayPath.Uniqueness

/-! The actual infinite-array process. The whole-track depth measure is
constructed by Ionescu--Tulcea and then measurably decoded into the typed
càdlàg interlacing path space. Every finite-depth Markov law is proved for
that constructed measure; uniqueness is on the evaluation sigma-algebra. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
namespace DetStructures.ArrayPath

/-- Canonical law of the infinite interlacing-array random path. -/
def processMeasure (E : Environment) (ρ : (N : ℕ) → PMF (State N)) : Measure Space :=
  (traceDepthMeasure E ρ).map toPath

instance processMeasure_probability (E : Environment) (ρ : (N : ℕ) → PMF (State N)) :
    IsProbabilityMeasure (processMeasure E ρ) := by
  unfold processMeasure
  infer_instance

/-- The constructed law has all of the source finite-depth process laws.
No path-realization, extension, or FDD premise is assumed. -/
theorem processMeasure_processLaw (E : Environment) (ρ : (N : ℕ) → PMF (State N))
    (hρ : InitialConsistent ρ) (ha : ∀ N : ℕ, SupportedAdmissible (ρ N)) :
    ProcessLaw E ρ (processMeasure E ρ) := by
  refine ⟨inferInstance, ?_⟩
  intro N m times hmono a
  rw [processMeasure, Measure.map_apply measurable_toPath
    (measurableSet_eq_fun
      (Measurable.of_eval fun j => measurable_finite_eval N (times j)) measurable_const)]
  change traceDepthMeasure E ρ
    {ω | (fun j => restrict N (eval (times j) (toPath ω))) = a} = _
  have he : {ω : TraceDepthTrajectory |
      (fun j => restrict N (eval (times j) (toPath ω))) = a} =ᵐ[traceDepthMeasure E ρ]
      {ω | (fun j => decodeFinite (ω N) (times j)) = a} := by
    filter_upwards [traceDepthMeasure_ae_restrict_toPath E ρ hρ ha] with ω hω
    simp only [hω]
  rw [measure_congr he]
  have hpre : {ω : TraceDepthTrajectory | (fun j => decodeFinite (ω N) (times j)) = a} =
      (fun ω : TraceDepthTrajectory => ω N) ⁻¹'
        {v : Trace N | (fun j => decodeFinite v (times j)) = a} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply N)
    (measurableSet_eq_fun (Measurable.of_eval fun j => measurable_decodeFinite (times j))
      measurable_const), traceDepthMeasure_marginal E ρ hρ N]
  exact finiteTraceMeasure_decode_fdd E N (ρ N) times hmono a

/-- Existence and uniqueness of the actual infinite interlacing-array process
for every consistent admissible family of finite-depth initial laws. -/
theorem construction : ConstructionTarget := by
  intro E ρ hρ ha
  refine ⟨processMeasure E ρ, processMeasure_processLaw E ρ hρ ha, ?_⟩
  intro μ hμ
  exact processLaw_unique hμ (processMeasure_processLaw E ρ hρ ha)

end DetStructures.ArrayPath
