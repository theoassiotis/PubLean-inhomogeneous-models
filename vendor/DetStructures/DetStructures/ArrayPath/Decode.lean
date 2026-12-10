module

public import DetStructures.ArrayPath.Depth
public import DetStructures.ArrayPath.RationalDecode
public import DetStructures.ArrayPath.Space
public import DetStructures.PackedLaw.Decode

/-! Decoding the actual countable depth law into genuine infinite càdlàg paths. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped Topology
namespace DetStructures.ArrayPath

def GoodTrace {N : ℕ} (v : Trace N) : Prop :=
  Monotone v ∧ (∀ q, Admissible (v q)) ∧
    (∀ q : ℚ, q ≤ 0 → v q = v 0) ∧
      ∀ q : ℚ, ∃ r : ℚ, q < r ∧ v r = v q

def CoherentTrace (ω : TraceDepthTrajectory) : Prop :=
  ∀ N : ℕ, traceProject N (ω (N + 1)) = ω N

def GoodTower (ω : TraceDepthTrajectory) : Prop :=
  CoherentTrace ω ∧ ∀ N, GoodTrace (ω N)

theorem measurableSet_goodTrace (N : ℕ) : MeasurableSet {v : Trace N | GoodTrace v} := by
  have hm : MeasurableSet {v : Trace N | Monotone v} := by
    simp only [Monotone, Pi.le_def, Set.ofPred_forall]
    measurability
  have ha : MeasurableSet {v : Trace N | ∀ q, Admissible (v q)} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro q
    exact (measurable_pi_apply q : Measurable (fun v : Trace N => v q))
      (Set.to_countable {a : State N | Admissible a} |>.measurableSet)
  have hz : MeasurableSet {v : Trace N | ∀ q : ℚ, q ≤ 0 → v q = v 0} := by
    simp only [Set.ofPred_forall]
    measurability
  have hp : MeasurableSet {v : Trace N | ∀ q : ℚ, ∃ r : ℚ, q < r ∧ v r = v q} := by
    simp only [Set.ofPred_forall, Set.ofPred_exists]
    measurability
  exact hm.inter (ha.inter (hz.inter hp))

theorem measurableSet_coherentTrace : MeasurableSet {ω | CoherentTrace ω} := by
  simp only [CoherentTrace, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro N
  exact measurableSet_eq_fun ((measurable_traceProject N).comp (measurable_pi_apply (N+1)))
    (measurable_pi_apply N)

theorem measurableSet_goodTower : MeasurableSet {ω | GoodTower ω} := by
  have hg : MeasurableSet {ω : TraceDepthTrajectory | ∀ N, GoodTrace (ω N)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun N =>
      (measurableSet_goodTrace N).preimage (measurable_pi_apply N)
  exact measurableSet_coherentTrace.inter hg

theorem finiteTraceMeasure_ae_goodTrace (E : Environment) (N : ℕ) (ρ : PMF (State N))
    (hρ : SupportedAdmissible ρ) : ∀ᵐ v ∂finiteTraceMeasure E N ρ, GoodTrace v := by
  filter_upwards [finiteTraceMeasure_ae_monotone E N ρ,
    finiteTraceMeasure_ae_admissible E N ρ hρ,
    finiteTraceMeasure_ae_nonpositive E N ρ,
    finiteTraceMeasure_ae_right_plateau E N ρ] with v hm ha hz hp
  exact ⟨hm, ha, hz, hp⟩

theorem traceDepthMeasure_ae_goodTower (E : Environment) (ρ : (N : ℕ) → PMF (State N))
    (hρ : InitialConsistent ρ) (ha : ∀ N, SupportedAdmissible (ρ N)) :
    ∀ᵐ ω ∂traceDepthMeasure E ρ, GoodTower ω := by
  have hgood : ∀ᵐ ω ∂traceDepthMeasure E ρ, ∀ N, GoodTrace (ω N) := by
    rw [ae_all_iff]
    intro N
    have h : ∀ᵐ v ∂(traceDepthMeasure E ρ).map (fun ω => ω N), GoodTrace v := by
      rw [traceDepthMeasure_marginal E ρ hρ N]
      exact finiteTraceMeasure_ae_goodTrace E N (ρ N) (ha N)
    exact ae_of_ae_map (measurable_pi_apply N).aemeasurable h
  filter_upwards [traceDepthMeasure_coherent E ρ hρ, hgood] with ω hc hg
  exact ⟨hc, hg⟩

def decodeTower (ω : TraceDepthTrajectory) (t : ℝ) : InfiniteState :=
  decodeDepth (fun N => decodeFinite (ω N) t)

theorem measurable_decodeTower (t : ℝ) : Measurable (fun ω => decodeTower ω t) :=
  measurable_decodeDepth.comp (Measurable.of_eval fun N =>
    (measurable_decodeFinite t).comp (measurable_pi_apply N))

theorem decodeTower_isCadlag (ω : TraceDepthTrajectory) : IsCadlag (decodeTower ω) := by
  apply isCadlag_pi
  intro n
  apply isCadlag_pi
  intro i
  exact (decodeFinite_isCadlag (ω (max n i + 1))).continuous_comp
    (show Continuous (fun a : State (max n i + 1) => entry a n i) from
      continuous_of_discreteTopology)

theorem restrict_decodeTower (ω : TraceDepthTrajectory) (hω : CoherentTrace ω)
    (t : ℝ) (N : ℕ) : restrict N (decodeTower ω t) = decodeFinite (ω N) t := by
  apply restrict_decodeDepth
  intro M
  rw [← decodeFinite_project]
  exact congrArg (fun v => decodeFinite v t) (hω M)

theorem decodeTower_admissible (ω : TraceDepthTrajectory) (hω : GoodTower ω)
    (t : ℝ) : InfiniteAdmissible (decodeTower ω t) := by
  intro N
  rw [restrict_decodeTower ω hω.1 t N]
  exact decodeFinite_admissible (hω.2 N).1 (hω.2 N).2.1 t

theorem decodeTower_nonpositive (ω : TraceDepthTrajectory) (hω : GoodTower ω)
    (t : ℝ) (ht : t ≤ 0) : decodeTower ω t = decodeTower ω 0 := by
  apply congrArg decodeDepth
  funext N
  have hzt := decodeFinite_nonpos (hω.2 N).1 (hω.2 N).2.2.1
    ((hω.2 N).2.2.2 0) ht
  have hz0 := decodeFinite_nonpos (hω.2 N).1 (hω.2 N).2.2.1
    ((hω.2 N).2.2.2 0) (t := 0) le_rfl
  exact hzt.trans hz0.symm

theorem decodeTower_regular (ω : TraceDepthTrajectory) (hω : GoodTower ω) :
    Regular (decodeTower ω) :=
  ⟨decodeTower_isCadlag ω, decodeTower_admissible ω hω,
    decodeTower_nonpositive ω hω⟩

def toPath (ω : TraceDepthTrajectory) : Space :=
  if hω : GoodTower ω then ⟨decodeTower ω, decodeTower_regular ω hω⟩ else packedPath

theorem toPath_eval_of_good (ω : TraceDepthTrajectory) (hω : GoodTower ω) (t : ℝ) :
    eval t (toPath ω) = decodeTower ω t := by
  simp only [toPath, dite_eq_left hω, eval]

theorem measurable_toPath : Measurable toPath := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro t
  change Measurable (fun ω => (toPath ω).val t)
  have h : (fun ω => (toPath ω).val t) =
      (fun ω => if GoodTower ω then decodeTower ω t else packedInfinite) := by
    funext ω
    by_cases hω : GoodTower ω <;> simp [toPath, hω, packedPath]
  rw [h]
  exact (measurable_decodeTower t).ite measurableSet_goodTower measurable_const

theorem restrict_toPath_of_good (ω : TraceDepthTrajectory) (hω : GoodTower ω)
    (t : ℝ) (N : ℕ) : restrict N (eval t (toPath ω)) = decodeFinite (ω N) t := by
  rw [toPath_eval_of_good ω hω t]
  exact restrict_decodeTower ω hω.1 t N

theorem traceDepthMeasure_ae_restrict_toPath (E : Environment)
    (ρ : (N : ℕ) → PMF (State N)) (hρ : InitialConsistent ρ)
    (ha : ∀ N, SupportedAdmissible (ρ N)) :
    ∀ᵐ ω ∂traceDepthMeasure E ρ, ∀ t : ℝ, ∀ N : ℕ,
      restrict N (eval t (toPath ω)) = decodeFinite (ω N) t := by
  filter_upwards [traceDepthMeasure_ae_goodTower E ρ hρ ha] with ω hω t N
  exact restrict_toPath_of_good ω hω t N

end DetStructures.ArrayPath
