module

public import InhomogeneousModels.ConditionedDiscreteGauge
public import InhomogeneousModels.DiscreteArrayProcess
public import DetStructures.Gibbs

/-! Genuine independent tilted Bernoulli/geometric probability rows for
Definition 2.27. Stochasticity is an explicit hypothesis on the actual scalar
laws, not a new bound silently added to Theorem 2.28. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace InhomogeneousModels.ConditionedDiscrete

/-- The source assumes an actual independent stochastic process. This is its
literal one-step scalar probability premise. -/
def ScalarProbability (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) : Prop :=
  ∀ i x, DetStructures.CountingProbability (scalar a kind (γ i) (hγ i) x)

theorem geometric_scalarProbability (a : Rates) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, Kind.geometric.levelKind.admissible (γ i)) :
    ScalarProbability a .geometric γ hγ := by
  intro i x
  exact ⟨KilledDiscrete.geometricMass_nonneg _ zero_le_one x,
    (KilledDiscrete.geometricMass_hasSum _ zero_le_one x).summable,
    (KilledDiscrete.geometricMass_hasSum _ zero_le_one x).tsum_eq⟩

/-- A sufficient source spatial bound for Bernoulli; the general construction
below retains the exact ScalarProbability premise. -/
theorem bernoulli_scalarProbability (a : Rates) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, Kind.bernoulli.levelKind.admissible (γ i)) (ha : a.upper≤1) :
    ScalarProbability a .bernoulli γ hγ := by
  intro i x
  have hb := tiltedRates_bernoulli_admissible a (hγ i) ha
  exact ⟨KilledDiscrete.bernoulliMass_nonneg _ hb x,
    (KilledDiscrete.bernoulliMass_hasSum _ 1 x).summable,
    (KilledDiscrete.bernoulliMass_hasSum _ 1 x).tsum_eq⟩

/-- Actual independent endpoint probability measure: one scalar probability
row per particle, with no permutation of particle parameters. -/
def independentLaw (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i))
    (hp : ScalarProbability a kind γ hγ) (x : KilledDiscrete.Config n) :
    Measure (KilledDiscrete.Config n) :=
  Measure.pi (fun i => (DetStructures.Path.rowPMF (scalar a kind (γ i) (hγ i)) (hp i) (x i)).toMeasure)

instance independentLaw_probability (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x : KilledDiscrete.Config n) : IsProbabilityMeasure (independentLaw a kind γ hγ hp x) := by
  unfold independentLaw
  infer_instance

theorem independentMass_nonneg (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x y : KilledDiscrete.Config n) : 0 ≤ independentMass a kind γ hγ x y :=
  Finset.prod_nonneg (fun i _ => (hp i (x i)).1 (y i))

theorem independentLaw_singleton (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x y : KilledDiscrete.Config n) :
    independentLaw a kind γ hγ hp x {y}=ENNReal.ofReal (independentMass a kind γ hγ x y) := by
  rw [independentLaw,Measure.pi_singleton]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    DetStructures.Path.rowPMF,independentMass,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (hp i (x i)).1 (y i))]
  rfl

theorem independentMass_probability (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x : KilledDiscrete.Config n) : DetStructures.CountingProbability (independentMass a kind γ hγ x) := by
  have he : (fun y => ((independentLaw a kind γ hγ hp x).toPMF y).toReal)=independentMass a kind γ hγ x := by
    funext y
    change ((independentLaw a kind γ hγ hp x) {y}).toReal=_
    rw [independentLaw_singleton,ENNReal.toReal_ofReal (independentMass_nonneg a kind γ hγ hp x y)]
  rw [← he]
  exact DetStructures.pmf_toReal_countingProbability _

/-- One independent product update followed by the exact source killing map.
Bernoulli and geometric retain their different collision conventions. -/
def killedStep (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x : W n) : PMF (Option (W n)) :=
  (independentLaw a kind γ hγ hp x.val).toPMF.map (KilledDiscrete.killEndpoint kind.step x)

theorem killedStep_some (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x y : W n) :
    killedStep a kind γ hγ hp x (some y)=ENNReal.ofReal (killedMass a kind γ hγ x.val y.val) := by
  unfold killedStep
  rw [PMF.map_apply,tsum_eq_single y.val]
  · by_cases hs : KilledDiscrete.SurvivesStep kind.step x.val y.val
    · have he : some y=KilledDiscrete.killEndpoint kind.step x y.val := by
        simp only [KilledDiscrete.killEndpoint,dite_eq_left hs]
      rw [ite_eq_left he]
      change independentLaw a kind γ hγ hp x.val {y.val}=_
      rw [independentLaw_singleton]
      simp only [killedMass,ite_eq_left hs]
    · simp [KilledDiscrete.killEndpoint,hs,killedMass]
  · intro z hz
    have he : some y≠KilledDiscrete.killEndpoint kind.step x z := by
      intro he
      unfold KilledDiscrete.killEndpoint at he
      split_ifs at he with hs
      exact hz (congrArg Subtype.val (Option.some.inj he.symm))
    simp only [ite_eq_right he]

def cemeteryStep (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ) :
    Option (W n) → PMF (Option (W n))
  | none => PMF.pure none
  | some x => killedStep a kind γ hγ hp x

def cemeteryMass (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x y : Option (W n)) : ℝ := (cemeteryStep a kind γ hγ hp x y).toReal

theorem cemeteryMass_probability (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x : Option (W n)) : DetStructures.CountingProbability (cemeteryMass a kind γ hγ hp x) :=
  DetStructures.pmf_toReal_countingProbability _

theorem killedMass_nonneg (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x y : KilledDiscrete.Config n) : 0 ≤ killedMass a kind γ hγ x y := by
  unfold killedMass
  split_ifs
  · exact independentMass_nonneg a kind γ hγ hp x y
  · exact le_rfl

theorem cemeteryMass_some (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x y : W n) : cemeteryMass a kind γ hγ hp (some x) (some y)=killedMass a kind γ hγ x.val y.val := by
  rw [cemeteryMass,cemeteryStep,killedStep_some,
    ENNReal.toReal_ofReal (killedMass_nonneg a kind γ hγ hp x.val y.val)]

theorem cemeteryMass_none (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (y : Option (W n)) : cemeteryMass a kind γ hγ hp none y=DetStructures.delta none y := by
  by_cases hy : y=none <;> simp [cemeteryMass,cemeteryStep,PMF.pure_apply,DetStructures.delta,hy,eq_comm]

end InhomogeneousModels.ConditionedDiscrete
