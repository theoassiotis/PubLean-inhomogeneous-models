module

public import InhomogeneousModels.ConditionedDiscreteForeverCore
public import Mathlib.Probability.ConditionalProbability

/-! Conditioning the actual independent Bernoulli/geometric trajectories
on no source collision or intersection at any time, as in Theorem 2.28. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Preorder ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace InhomogeneousModels.ConditionedDiscrete

/-- The actual probability of surviving the first t source update edges. -/
def finiteSurvivalProbability (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (t : ℕ) (x : W n) : ℝ :=
  ((independentMeasure a kind γ hγ hp x.val) (SafeEdges (KilledDiscrete.SurvivesStep kind.step) t)).toReal

/-- The probability of the literal infinite no-intersection event. -/
def survivalProbability (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x : W n) : ℝ :=
  ((independentMeasure a kind γ hγ hp x.val) (ForeverEdges (KilledDiscrete.SurvivesStep kind.step))).toReal

/-- Sum the actual surviving endpoint events over the strict chamber. -/
theorem finiteSurvivalProbability_eq_sum (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (t : ℕ) (x : W n) :
    finiteSurvivalProbability a kind γ hγ hp t x =
      ∑' y : W n, kernelPower (fun z w : W n => killedMass a kind γ hγ z.val w.val) t x y := by
  let R : KilledDiscrete.Config n → KilledDiscrete.Config n → Prop := KilledDiscrete.SurvivesStep kind.step
  let μ := independentMeasure a kind γ hγ hp x.val
  have he : SafeEdges R t =ᵐ[μ] ⋃ y : W n, NonintersectionEvent kind t y.val := by
    filter_upwards [DetStructures.Path.trajectoryMeasure_initial_ae
      (independentMass a kind γ hγ) (independentMass_probability a kind γ hγ hp) x.val] with ω hω
    apply propext
    constructor
    · intro hs
      have hstrict : StrictMono (ω t) := by
        cases t with
        | zero => simpa only [hω] using x.property
        | succ t => exact KilledDiscrete.survivesStep_strictMono kind.step _ _ (hs t (by omega))
      exact mem_iUnion.mpr ⟨⟨ω t,hstrict⟩,rfl,hs⟩
    · intro h
      obtain ⟨y,hy⟩ := mem_iUnion.mp h
      exact hy.2
  have hm (y : W n) : MeasurableSet (NonintersectionEvent kind t y.val) := by
    unfold NonintersectionEvent EdgeEvent
    measurability
  have hd : Pairwise (fun y z : W n => Disjoint
      (NonintersectionEvent kind t y.val) (NonintersectionEvent kind t z.val)) := by
    intro y z hyz
    apply Set.disjoint_left.mpr
    rintro ω ⟨hy,_⟩ ⟨hz,_⟩
    exact hyz (Subtype.ext (hy.symm.trans hz))
  unfold finiteSurvivalProbability
  rw [measure_congr he,measure_iUnion hd hm,ENNReal.tsum_toReal_eq]
  · exact tsum_congr (fun y => independentMeasure_nonintersection a kind γ hγ hp t x y)
  · intro y
    exact measure_ne_top _ _

/-- Continuity from above identifies the infinite survival probability with
the limit of the literal finite-horizon survival probabilities. -/
theorem finiteSurvivalProbability_tendsto (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ) (x : W n) :
    Tendsto (fun t => finiteSurvivalProbability a kind γ hγ hp t x) atTop
      (𝓝 (survivalProbability a kind γ hγ hp x)) := by
  let R : KilledDiscrete.Config n → KilledDiscrete.Config n → Prop := KilledDiscrete.SurvivesStep kind.step
  let μ := independentMeasure a kind γ hγ hp x.val
  have hm (t : ℕ) : MeasurableSet (SafeEdges R t) := by unfold SafeEdges; measurability
  have ha : Antitone (fun t : ℕ => SafeEdges R t) := by
    intro t s hts ω hω k hk
    exact hω k (hk.trans_le hts)
  have he : (⋂ t : ℕ, SafeEdges R t)=ForeverEdges R := by
    ext ω
    simp only [mem_iInter,SafeEdges,ForeverEdges,mem_ofPred_eq]
    exact ⟨fun h k => h (k+1) k (by omega),fun h _ k _ => h k⟩
  have h := tendsto_measure_iInter_atTop (μ := μ) (fun t => (hm t).nullMeasurableSet)
    ha ⟨0,measure_ne_top _ _⟩
  rw [he] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h

private def endpointPrefix {α : Type*} (t : ℕ) (y : α) : Set (Finset.Iic t → α) :=
  {v | v ⟨t,Finset.mem_Iic.mpr le_rfl⟩=y}

private theorem endpointPrefix_preimage {α : Type*} (t : ℕ) (y : α) :
    frestrictLe t ⁻¹' endpointPrefix t y = {ω : ℕ → α | ω t=y} := rfl

/-- The survival harmonic factor on the original independent trajectory.
This is the probabilistic conditioning identity used after (102). -/
theorem independentMeasure_forever_endpoint (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (t : ℕ) (x y : W n) :
    ((independentMeasure a kind γ hγ hp x.val)
      ({ω | ω t=y.val} ∩ ForeverEdges (KilledDiscrete.SurvivesStep kind.step))).toReal =
      kernelPower (fun z w : W n => killedMass a kind γ hγ z.val w.val) t x y *
        survivalProbability a kind γ hγ hp y := by
  have h := pinnedPrefix_forever_factorization (independentMass a kind γ hγ)
    (independentMass_probability a kind γ hγ hp) (KilledDiscrete.SurvivesStep kind.step)
    x.val y.val t (endpointPrefix t y.val) (fun v hv => hv)
  rw [endpointPrefix_preimage] at h
  have he : {ω : ℕ → KilledDiscrete.Config n | ω t=y.val} ∩
      SafeEdges (KilledDiscrete.SurvivesStep kind.step) t=NonintersectionEvent kind t y.val := by
    ext ω
    rfl
  rw [he] at h
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul] at hr
  exact hr.trans (congrArg (fun r => r * survivalProbability a kind γ hγ hp y)
    (independentMeasure_nonintersection a kind γ hγ hp t x y))

/-- The actual independent path probability conditioned on forever survival. -/
def conditionedMeasure (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x : W n) : Measure (ℕ → KilledDiscrete.Config n) :=
  ProbabilityTheory.cond (independentMeasure a kind γ hγ hp x.val)
    (ForeverEdges (KilledDiscrete.SurvivesStep kind.step))

/-- Positive infinite survival makes the conditioned path an honest
probability measure, as required in Theorem 2.28. -/
theorem conditionedMeasure_probability (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x : W n) (hx : 0 < survivalProbability a kind γ hγ hp x) :
    IsProbabilityMeasure (conditionedMeasure a kind γ hγ hp x) := by
  apply ProbabilityTheory.cond_isProbabilityMeasure
  intro hzero
  simp only [survivalProbability,hzero,ENNReal.toReal_zero,lt_self_iff_false] at hx

/-- The source's transition law after conditioning. The sole remaining
input to use a proposed (h) is its identification with the actual
infinite-survival probability. -/
theorem conditionedMeasure_endpoint (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (t : ℕ) (x y : W n) :
    ((conditionedMeasure a kind γ hγ hp x) {ω | ω t=y.val}).toReal =
      kernelPower (fun z w : W n => killedMass a kind γ hγ z.val w.val) t x y *
        survivalProbability a kind γ hγ hp y / survivalProbability a kind γ hγ hp x := by
  have hm : MeasurableSet (ForeverEdges (KilledDiscrete.SurvivesStep (n := n) kind.step)) := by
    unfold ForeverEdges
    measurability
  rw [conditionedMeasure,ProbabilityTheory.cond_apply hm,ENNReal.toReal_mul,
    ENNReal.toReal_inv,Set.inter_comm,independentMeasure_forever_endpoint]
  unfold survivalProbability
  ring

/-- The conditioned path is supported on the original source event of
surviving every Bernoulli or geometric update edge. -/
theorem conditionedMeasure_ae_forever (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x : W n) :
    ∀ᵐ ω ∂conditionedMeasure a kind γ hγ hp x,
      ∀ k, KilledDiscrete.SurvivesStep kind.step (ω k) (ω (k+1)) := by
  have hm : MeasurableSet (ForeverEdges (KilledDiscrete.SurvivesStep (n := n) kind.step)) := by
    unfold ForeverEdges
    measurability
  exact ProbabilityTheory.ae_cond_mem
    (μ := independentMeasure a kind γ hγ hp x.val) hm

/-- The conditioned path retains the prescribed strict initial row. -/
theorem conditionedMeasure_ae_initial (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x : W n) :
    ∀ᵐ ω ∂conditionedMeasure a kind γ hγ hp x, ω 0=x.val := by
  apply Measure.AbsolutelyContinuous.ae_le
    (ProbabilityTheory.cond_absolutelyContinuous (μ := independentMeasure a kind γ hγ hp x.val)
      (s := ForeverEdges (KilledDiscrete.SurvivesStep kind.step)))
  exact DetStructures.Path.trajectoryMeasure_initial_ae
    (independentMass a kind γ hγ) (independentMass_probability a kind γ hγ hp) x.val

/-- Every time slice of the actual conditioned independent process is a
strict chamber row. -/
theorem conditionedMeasure_ae_chamber (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x : W n) :
    ∀ᵐ ω ∂conditionedMeasure a kind γ hγ hp x, ∀ t, StrictMono (ω t) := by
  filter_upwards [conditionedMeasure_ae_forever a kind γ hγ hp x,
    conditionedMeasure_ae_initial a kind γ hγ hp x] with ω hsafe hzero t
  cases t with
  | zero => simpa only [hzero] using x.property
  | succ t => exact KilledDiscrete.survivesStep_strictMono kind.step _ _ (hsafe t)

/-- The Doob transition built from the actual infinite-survival probability. -/
def foreverTransition (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (t : ℕ) (x y : W n) : ℝ :=
  kernelPower (fun z w : W n => killedMass a kind γ hγ z.val w.val) t x y *
    survivalProbability a kind γ hγ hp y / survivalProbability a kind γ hγ hp x

                                                                     
                                                                         
theorem conditionedMeasure_pinnedPrefix (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x y z : W n) (m d : ℕ) (A : Set (Finset.Iic m → KilledDiscrete.Config n))
    (hA : ∀ v ∈ A, v ⟨m,Finset.mem_Iic.mpr le_rfl⟩=y.val)
    (hy : 0 < survivalProbability a kind γ hγ hp y) :
    ((conditionedMeasure a kind γ hγ hp x)
      {ω | frestrictLe m ω ∈ A ∧ ω (m+d)=z.val}).toReal =
      ((conditionedMeasure a kind γ hγ hp x) (frestrictLe m ⁻¹' A)).toReal *
        foreverTransition a kind γ hγ hp d y z := by
  let p := independentMass a kind γ hγ
  let hp' := independentMass_probability a kind γ hγ hp
  let R : KilledDiscrete.Config n → KilledDiscrete.Config n → Prop :=
    KilledDiscrete.SurvivesStep kind.step
  have hm : MeasurableSet (ForeverEdges R) := by unfold ForeverEdges; measurability
  have hJ := congrArg ENNReal.toReal
    (pinnedPrefix_endpoint_forever_factorization p hp' R x.val y.val z.val m A hA d)
  have hP := congrArg ENNReal.toReal
    (pinnedPrefix_forever_factorization p hp' R x.val y.val m A hA)
  simp only [ENNReal.toReal_mul] at hJ hP
  have hK : (DetStructures.Path.ennPower
      (fun u v : KilledDiscrete.Config n => ENNReal.ofReal (if R u v then p u v else 0)) d
        y.val z.val).toReal =
      kernelPower (fun u v : W n => killedMass a kind γ hγ u.val v.val) d y z := by
    change (DetStructures.Path.ennPower
      (fun u v : KilledDiscrete.Config n => ENNReal.ofReal (killedMass a kind γ hγ u v)) d
        y.val z.val).toReal = _
    rw [killedEnnPower_restrict,killedEnnPower_toReal a kind γ hγ hp]
  rw [hK] at hJ
  unfold conditionedMeasure
  rw [ProbabilityTheory.cond_apply hm,ProbabilityTheory.cond_apply hm]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv]
  rw [Set.inter_comm (ForeverEdges R),Set.inter_comm (ForeverEdges R)]
  change _ * ((DetStructures.Path.trajectoryMeasure p hp' x.val)
      ({ω | frestrictLe m ω ∈ A ∧ ω (m+d)=z.val} ∩ ForeverEdges R)).toReal =
    _ * ((DetStructures.Path.trajectoryMeasure p hp' x.val)
      (frestrictLe m ⁻¹' A ∩ ForeverEdges R)).toReal * _
  rw [hJ,hP]
  change _ * (_ * _ * survivalProbability a kind γ hγ hp z) =
    _ * (_ * survivalProbability a kind γ hγ hp y) * foreverTransition a kind γ hγ hp d y z
  unfold foreverTransition
  field_simp [hy.ne']

end InhomogeneousModels.ConditionedDiscrete
