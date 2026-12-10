module

public import DetStructures.ArrayPath.Finite
public import DetStructures.ArrayPath.RationalDecode

/-! Exact agreement of the measurable rational decoder with the constructed
finite-depth path, and its full finite-dimensional law. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
namespace DetStructures.ArrayPath

/-- The decoder reconstructs the actual finite-depth interpolation at all real
 times simultaneously, almost surely under every initial probability law. -/
theorem finiteSampleMeasure_ae_decode (E : Environment) (N : ℕ) (ρ : PMF (State N)) :
    ∀ᵐ ω ∂finiteSampleMeasure E N ρ, ∀ t : ℝ,
      decodeFinite (traceOfSample ω) t = Path.timeState t ω := by
  filter_upwards [finiteSampleMeasure_ae_monotone E N ρ] with ω hω t
  exact decodeFinite_ratTrace hω (sample_cadlag ω).isRightContinuous t

/-- The measurable decoded rational law has the genuine full real-time FDD of
push-block dynamics, for arbitrary initial PMFs and ordered nonnegative times. -/
theorem finiteTraceMeasure_decode_fdd (E : Environment) (N : ℕ) (ρ : PMF (State N))
    {n : ℕ} (times : Fin (n+1) → ℝ≥0) (hmono : Monotone times)
    (a : Fin (n+1) → State N) :
    finiteTraceMeasure E N ρ {v | (fun j => decodeFinite v (times j)) = a} =
      ENNReal.ofReal (fdd (pushBlock E N) (fun x => (ρ x).toReal)
        (fun j => (times j : ℝ)) a) := by
  rw [finiteTraceMeasure, Measure.map_apply (measurable_traceOfSample N)
    (measurableSet_eq_fun
      (Measurable.of_eval fun j => measurable_decodeFinite (times j)) measurable_const)]
  change finiteSampleMeasure E N ρ
    {ω | (fun j => decodeFinite (traceOfSample ω) (times j)) = a} = _
  have he : {ω : Path.Sample (State N) |
      (fun j => decodeFinite (traceOfSample ω) (times j)) = a} =ᵐ[
        finiteSampleMeasure E N ρ]
      {ω | (fun j => Path.timeState (times j) ω) = a} := by
    filter_upwards [finiteSampleMeasure_ae_decode E N ρ] with ω hω
    simp only [hω]
  rw [measure_congr he]
  exact finiteSampleMeasure_fdd E N ρ times hmono a

/-- The actual decoded process starts with exactly the specified PMF. -/
theorem finiteTraceMeasure_decode_zero (E : Environment) (N : ℕ) (ρ : PMF (State N)) :
    (finiteTraceMeasure E N ρ).map (fun v => decodeFinite v 0) = ρ.toMeasure := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (measurable_decodeFinite 0) (measurableSet_singleton a),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  have h := finiteTraceMeasure_decode_fdd E N ρ (n := 0)
    (fun _ => (0 : ℝ≥0)) monotone_const (fun _ => a)
  have he : {v : Trace N | (fun _ : Fin 1 => decodeFinite v 0) = (fun _ => a)} =
      (fun v => decodeFinite v 0) ⁻¹' {a} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  simp only [NNReal.coe_zero] at h
  rw [he] at h
  simpa [fdd, pushBlock_zero, delta, ENNReal.ofReal_toReal (ρ.apply_ne_top a)] using h

end DetStructures.ArrayPath
