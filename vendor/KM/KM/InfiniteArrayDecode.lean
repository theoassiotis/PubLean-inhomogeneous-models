module

public import KM.InfiniteArraySpace

/-! A total measurable decoder from whole rational infinite-array traces to
actual càdlàg, admissible infinite-array paths. The fallback is the concrete
packed constant path. No process-law existence or projectivity is assumed. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Set Filter
open scoped Topology
namespace KM.InfiniteArrayDecode
open DiscreteCadlag DiscreteCadlagOscillation

abbrev Trace := ℚ → KM.InfiniteState

/-- A Borel trace condition: discrete regularity in each cell, admissibility
at rational times and constancy before time zero. -/
def GoodTrace (v : Trace) : Prop :=
  (∀ l i : ℕ, RegularTrace (fun q => v q l i)) ∧
  (∀ d : ℕ, ∀ q : ℚ, KM.Admissible (KM.restrictArray d (v q))) ∧
    ∀ q : ℚ, q ≤ 0 → v q = v 0

/-- Finite-coordinate restriction is measurable for the actual discrete
finite-depth state measurable space. -/
theorem measurable_restrictArray (d : ℕ) : Measurable (KM.restrictArray d) := by
  apply measurable_to_countable'
  intro b
  have he : (KM.restrictArray d) ⁻¹' {b} =
      ⋂ l : Fin d, ⋂ i : Fin d, {a : KM.InfiniteState | a l.val i.val = b l i} := by
    ext a
    simp [KM.restrictArray, funext_iff]
  rw [he]
  exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun i =>
    measurableSet_eq_fun ((measurable_pi_apply i.val).comp (measurable_pi_apply l.val))
      measurable_const

theorem measurableSet_goodTrace : MeasurableSet {v : Trace | GoodTrace v} := by
  unfold GoodTrace
  simp only [ofPred_and, ofPred_forall]
  refine (MeasurableSet.iInter fun l => MeasurableSet.iInter fun i => ?_).inter
    ((MeasurableSet.iInter fun d => MeasurableSet.iInter fun q => ?_).inter ?_)
  · apply measurableSet_regularTrace.preimage
    apply Measurable.of_eval
    intro q
    exact (measurable_pi_apply i).comp
      ((measurable_pi_apply l).comp (measurable_pi_apply q))
  · exact (Set.to_countable {a : KM.State d | KM.Admissible a}).measurableSet.preimage
      ((measurable_restrictArray d).comp (measurable_pi_apply q))
  · apply MeasurableSet.iInter
    intro q
    apply MeasurableSet.iInter
    intro _
    exact measurableSet_eq_fun (measurable_pi_apply q) (measurable_pi_apply 0)

/-- Each cell uses the total natural-valued discrete càdlàg decoder. -/
def decodedArray (v : Trace) (t : ℝ) : KM.InfiniteState :=
  fun l i => decodeFunction (fun q => v q l i) t

theorem decodedArray_isCadlag (v : Trace) : IsCadlag (decodedArray v) where
  isRightContinuous t := tendsto_pi_nhds.mpr fun l => tendsto_pi_nhds.mpr fun i =>
    (decodeFunction_isCadlag (fun q => v q l i)).isRightContinuous t
  tendsto_nhdsLT t := by
    choose a ha using fun l i => (decodeFunction_isCadlag (fun q => v q l i)).tendsto_nhdsLT t
    exact ⟨a, tendsto_pi_nhds.mpr fun l => tendsto_pi_nhds.mpr (ha l)⟩

theorem decodedArray_rat {v : Trace} (hv : GoodTrace v) (q : ℚ) :
    decodedArray v (q : ℝ) = v q := by
  funext l i
  change decodeFunction (fun r => v r l i) (q : ℝ) = _
  rw [decodeFunction, ite_eq_left (hv.1 l i)]
  exact regularTrace_decode_rat (hv.1 l i) q

/-- Simultaneous finite-cell attainment transports the actual interlacing
conditions from rational traces to every real time. -/
theorem decodedArray_admissible {v : Trace} (hv : GoodTrace v) (t : ℝ) :
    KM.InfiniteAdmissible (decodedArray v t) := by
  intro d
  let u : ℚ → (Fin d × Fin d) → ℕ := fun q p => v q p.1.val p.2.val
  have hu : ∀ p : Fin d × Fin d, ∀ t : ℝ, ∃ n, RightValue (fun q => u q p) t n :=
    fun p => (finiteOscillation_goodTrace (hv.1 p.1.val p.2.val).1).1
  have hP : ∀ q, KM.Admissible (fun l i : Fin d => u q (l, i)) := hv.2.1 d
  have h := decodeCoordinates_property
    (P := fun a : (Fin d × Fin d) → ℕ => KM.Admissible (fun l i => a (l, i))) hu hP t
  have he : (fun l i : Fin d => decodeCoordinates u t (l, i)) =
      KM.restrictArray d (decodedArray v t) := by
    funext l i
    simp only [decodeCoordinates, u, KM.restrictArray, decodedArray, decodeFunction,
      ite_eq_left (hv.1 l.val i.val)]
  exact he ▸ h

/-- The decoded path keeps the rational trace's constant pre-zero extension. -/
theorem decodedArray_preZero {v : Trace} (hv : GoodTrace v) (t : ℝ) (ht : t ≤ 0) :
    decodedArray v t = decodedArray v 0 := by
  by_cases he : t = 0
  · subst t; rfl
  have ht0 : t < 0 := lt_of_le_of_ne ht he
  funext l i
  have hright : RightValue (fun q => v q l i) t (v 0 l i) := by
    obtain ⟨r, htr, hr0⟩ := exists_rat_btwn ht0
    refine ⟨r, htr, fun q _ hqr => ?_⟩
    have hq0 : q ≤ 0 := by exact_mod_cast
      ((by exact_mod_cast hqr : (q : ℝ) < r).trans hr0).le
    exact congrFun (congrFun (hv.2.2 q hq0) l) i
  change decodeFunction (fun q => v q l i) t = decodeFunction (fun q => v q l i) 0
  rw [decodeFunction, decodeFunction, ite_eq_left (hv.1 l i),
    ite_eq_left (hv.1 l i), rightDecode_eq_of_rightValue hright]
  simpa using (regularTrace_decode_rat (hv.1 l i) 0).symm

theorem decodedArray_regular {v : Trace} (hv : GoodTrace v) :
    InfiniteArraySpace.Regular (decodedArray v) :=
  ⟨decodedArray_isCadlag v, decodedArray_admissible hv, decodedArray_preZero hv⟩

/-- Total path decoder, using a concrete admissible constant fallback. -/
def toPath (v : Trace) : InfiniteArraySpace.Space :=
  if hv : GoodTrace v then ⟨decodedArray v, decodedArray_regular hv⟩
  else InfiniteArraySpace.packedPath


/-- Coordinate-trace extraction is measurable in the evaluation sigma algebra. -/
theorem measurable_cellTrace (l i : ℕ) :
    Measurable (fun v : Trace => fun q : ℚ => v q l i) := by
  apply Measurable.of_eval
  intro q
  exact (measurable_pi_apply i).comp
    ((measurable_pi_apply l).comp (measurable_pi_apply q))

theorem measurable_decodedArray : Measurable decodedArray := by
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro l
  apply Measurable.of_eval
  intro i
  exact ((DiscreteCadlagOscillation.measurable_eval t).comp measurable_decodePath).comp
    (measurable_cellTrace l i)

theorem toPath_of_good {v : Trace} (hv : GoodTrace v) :
    (toPath v).val = decodedArray v := by
  simp only [toPath, dite_eq_left hv]

theorem measurable_toPath : Measurable toPath := by
  have hm : Measurable (fun v : Trace => (toPath v).val) := by
    have he : (fun v : Trace => (toPath v).val) =
        fun v => if GoodTrace v then decodedArray v else
          (InfiniteArraySpace.packedPath).val := by
      funext v
      unfold toPath
      split_ifs <;> rfl
    rw [he]
    exact measurable_decodedArray.ite measurableSet_goodTrace measurable_const
  exact hm.subtype_mk

/-- Every rational coordinate is recovered under the explicit Borel criterion. -/
theorem toPath_rat {v : Trace} (hv : GoodTrace v) (q : ℚ) :
    InfiniteArraySpace.eval (q : ℝ) (toPath v) = v q := by
  change (toPath v).val (q : ℝ) = _
  rw [toPath_of_good hv]
  exact decodedArray_rat hv q

/-- Finite restriction agrees cellwise with the right-local decoder. -/
theorem restrict_toPath_eq_decodeFinite {v : Trace} (hv : GoodTrace v) (d : ℕ) (t : ℝ) :
    KM.restrictArray d (InfiniteArraySpace.eval t (toPath v)) =
      fun l i => rightDecode (fun q => v q l.val i.val) t := by
  funext l i
  change (toPath v).val t l.val i.val = _
  rw [toPath_of_good hv]
  exact ite_eq_left (hv.1 l.val i.val)

/-- The whole rational trace of an actual typed path. -/
def rationalTrace (ω : InfiniteArraySpace.Space) : Trace :=
  fun q => InfiniteArraySpace.eval (q : ℝ) ω

theorem measurable_rationalTrace : Measurable rationalTrace :=
  Measurable.of_eval fun q => InfiniteArraySpace.measurable_eval (q : ℝ)

theorem path_cell_isCadlag (ω : InfiniteArraySpace.Space) (l i : ℕ) :
    IsCadlag (fun t => InfiniteArraySpace.eval t ω l i) := by
  exact ω.property.1.continuous_comp ((continuous_apply i).comp (continuous_apply l))

/-- Actual càdlàg admissible paths satisfy the countable trace criterion. -/
theorem rationalTrace_good (ω : InfiniteArraySpace.Space) : GoodTrace (rationalTrace ω) := by
  refine ⟨fun l i => cadlag_ratTrace_regular (path_cell_isCadlag ω l i), ?_, ?_⟩
  · intro d q
    exact ω.property.2.1 (q : ℝ) d
  · intro q hq
    simpa only [rationalTrace, InfiniteArraySpace.eval, Rat.cast_zero] using
      ω.property.2.2 (q : ℝ) (by exact_mod_cast hq)

/-- Decoding recovers every actual typed path, without a support hypothesis. -/
theorem toPath_rationalTrace (ω : InfiniteArraySpace.Space) :
    toPath (rationalTrace ω) = ω := by
  apply Subtype.ext
  rw [toPath_of_good (rationalTrace_good ω)]
  funext t l i
  change decodeFunction (fun q => rationalTrace ω q l i) t = _
  rw [decodeFunction, ite_eq_left ((rationalTrace_good ω).1 l i)]
  exact rightDecode_cadlag_ratTrace (path_cell_isCadlag ω l i) t


/-- The decoder preserves the whole rational trace on regular traces. -/
theorem rationalTrace_toPath {v : Trace} (hv : GoodTrace v) :
    rationalTrace (toPath v) = v := by
  funext q
  exact toPath_rat hv q

/-- Conditional whole-trace law preservation. The premise is the explicit
Borel support condition, rather than an assumed process-law property. -/
theorem map_toPath_rationalTrace (μ : Measure Trace)
    (hμ : ∀ᵐ v ∂μ, GoodTrace v) :
    (μ.map toPath).map rationalTrace = μ := by
  rw [Measure.map_map measurable_rationalTrace measurable_toPath]
  have he : rationalTrace ∘ toPath =ᵐ[μ] id := by
    filter_upwards [hμ] with v hv
    exact rationalTrace_toPath hv
  rw [Measure.map_congr he, Measure.map_id]

/-- Every law on actual typed paths is recovered from its whole rational trace. -/
theorem map_rationalTrace_toPath (μ : Measure InfiniteArraySpace.Space) :
    (μ.map rationalTrace).map toPath = μ := by
  rw [Measure.map_map measurable_toPath measurable_rationalTrace]
  have he : toPath ∘ rationalTrace = id := by
    funext ω
    exact toPath_rationalTrace ω
  rw [he, Measure.map_id]

/-- Whole rational-time trace laws determine laws on the typed path carrier. -/
theorem measure_eq_of_map_rationalTrace_eq (μ ν : Measure InfiniteArraySpace.Space)
    (h : μ.map rationalTrace = ν.map rationalTrace) : μ = ν := by
  rw [← map_rationalTrace_toPath μ, h, map_rationalTrace_toPath ν]

end KM.InfiniteArrayDecode
