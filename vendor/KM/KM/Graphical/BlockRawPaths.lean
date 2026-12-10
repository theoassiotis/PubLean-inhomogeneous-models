module

public import KM.Graphical.BlockRawPathConstruction

/-! The cemetery-valued two-level path measures and the identification of
an entire lower projected path with its independent killed-row law. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace KM.Graphical.BlockRawPath

open BlockKernels BlockRawKernel BlockRawHistory BlockRawRational AdmissibleKilledProcess

/-- The actual raw upward law decoded from its joint rational trajectory. -/
def upPathLaw (R : Rates) (hA : AdmissibleRates R) {n : ℕ} (a : UpState R n) :
    Measure (PathSpace.Space (Option (UpState R n))) :=
  letI : Encodable (Option (UpState R n)) := Encodable.ofCountable _
  BlockRawRational.cadlagLaw none (upRow R hA) (some a)

/-- The actual raw same-size law decoded from its joint rational trajectory. -/
def samePathLaw (R : Rates) (hA : AdmissibleRates R) {n : ℕ} (a : SameState R n) :
    Measure (PathSpace.Space (Option (SameState R n))) :=
  letI : Encodable (Option (SameState R n)) := Encodable.ofCountable _
  BlockRawRational.cadlagLaw none (sameRow R hA) (some a)

instance upPathLaw_probability (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : UpState R n) : IsProbabilityMeasure (upPathLaw R hA a) := by
  unfold upPathLaw
  infer_instance

instance samePathLaw_probability (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : SameState R n) : IsProbabilityMeasure (samePathLaw R hA a) := by
  unfold samePathLaw
  infer_instance

private theorem lower_trace_relabel {R : Rates} (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (y : Option (Chamber R.lattice n)) :
    (BlockRawRational.law (lowerRow R hA dual) y).map (fun f (q : ℚ) => (f q).map chamberLive) =
      (AdmissibleKilledCemeteryMarkov.pathLaw R dual (y.map chamberLive)).map
        BlockRawTrace.rationalTrace := by
  have hm : Measurable (fun (f : ℚ → Option (Chamber R.lattice n)) (q : ℚ) =>
      (f q).map chamberLive) := Measurable.of_eval fun q =>
      (measurable_of_countable (f := Option.map chamberLive)).comp (measurable_pi_apply q)
  have hn : Measurable (fun (f : PathSpace.Space (AdmissibleKilledProcess.State R n)) (q : ℚ) =>
      (PathSpace.eval (q:ℝ) f).map liveChamber) := Measurable.of_eval fun q =>
      (measurable_of_countable (f := Option.map liveChamber)).comp (PathSpace.measurable_eval (q:ℝ))
  rw [lowerLaw_eq_actualTrace hA dual, Measure.map_map hm hn]
  apply congrArg (fun f => (AdmissibleKilledCemeteryMarkov.pathLaw R dual (y.map chamberLive)).map f)
  funext f q
  change ((PathSpace.eval (q:ℝ) f).map liveChamber).map chamberLive = PathSpace.eval (q:ℝ) f
  cases PathSpace.eval (q:ℝ) f <;> simp

/-- The entire lower projected càdlàg law is the actual killed row whenever
its rational trajectory is the checked lower marginal. -/
theorem lower_pathLaw_of_trace {R : Rates} (hA : AdmissibleRates R) (dual : Bool)
    {n : ℕ} {α : Type*} [Countable α] [TopologicalSpace (Option α)] [DiscreteTopology (Option α)]
    [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)]
    (μ : Measure (PathSpace.Space (Option α))) (p : α → Chamber R.lattice n)
    (y : Option (Chamber R.lattice n))
    (htrace : (μ.map BlockRawTrace.rationalTrace).map (fun f (q:ℚ) => (f q).map p) =
      BlockRawRational.law (lowerRow R hA dual) y) :
    μ.map (mapStates (Option.map (chamberLive ∘ p))) =
      AdmissibleKilledCemeteryMarkov.pathLaw R dual (y.map chamberLive) := by
  let : Encodable (AdmissibleKilledProcess.State R n) := Encodable.ofCountable _
  apply BlockRawTrace.pathLaw_eq_of_rationalTrace none
  have hp : Measurable (mapStates (Option.map (chamberLive ∘ p))) :=
    measurable_mapStates (measurable_of_countable _)
  rw [Measure.map_map BlockRawTrace.measurable_rationalTrace hp]
  have hm (g : Option α → Option (Chamber R.lattice n)) : Measurable (fun (f : ℚ → Option α) (q:ℚ) => g (f q)) :=
    Measurable.of_eval fun q => (measurable_of_countable (f := g)).comp (measurable_pi_apply q)
  have hn : Measurable (fun (f : ℚ → Option (Chamber R.lattice n)) (q:ℚ) =>
      (f q).map (chamberLive (R := R) (n := n))) :=
    Measurable.of_eval fun q => (measurable_of_countable (f := Option.map chamberLive)).comp (measurable_pi_apply q)
  have he : BlockRawTrace.rationalTrace ∘ mapStates (Option.map (chamberLive ∘ p)) =
      (fun f (q:ℚ) => (f q).map chamberLive) ∘
        ((fun f (q:ℚ) => (f q).map p) ∘ BlockRawTrace.rationalTrace) := by
    funext f q
    change (PathSpace.eval (q:ℝ) f).map (chamberLive ∘ p) =
      ((PathSpace.eval (q:ℝ) f).map p).map chamberLive
    rw [Option.map_map]
  rw [he, ← Measure.map_map hn ((hm _).comp BlockRawTrace.measurable_rationalTrace),
    ← Measure.map_map (hm _) BlockRawTrace.measurable_rationalTrace, htrace]
  exact lower_trace_relabel hA dual y

end KM.Graphical.BlockRawPath
