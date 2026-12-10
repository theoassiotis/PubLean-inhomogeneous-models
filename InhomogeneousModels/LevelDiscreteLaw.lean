module

public import InhomogeneousModels.LevelSourceWeights
public import InhomogeneousModels.LevelDiscreteTwoLevel
public import InhomogeneousModels.LevelDiscreteGibbs
public import InhomogeneousModels.DiscreteRowLaw
public import InhomogeneousModels.LevelTiltScalarContour

/-! The actual level-dependent discrete updates and the adjacent
intertwining of Proposition 6.14, with the exact spectral data of (15). -/
@[expose] public section

open scoped BigOperators NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels

open LevelAlternantBranching (segmentProduct)

/-- The two discrete models use the unit unshifted step from (15). -/
def LevelTiltKind.discreteStep : LevelTiltKind → Option DiscreteStep
  | .pureBirth => none
  | .bernoulli => some (.bernoulli 1)
  | .geometric => some (.geometric 1)

/-- Integer lags in either discrete branch are measured in model time. -/
def LevelTiltKind.natTime : (kind : LevelTiltKind) → ℕ → kind.Time
  | .pureBirth, k => k
  | .bernoulli, k => k
  | .geometric, k => k

/-- The actual local rates of Definition 2.23, indexed by zero-based row. -/
def tiltedLevelRates (kind : LevelTiltKind) (a : Rates) (γ : ℕ → ℝ)
    (hγ : ∀ k, kind.admissible (γ k)) (k : ℕ) : Rates :=
  tiltedRates kind a (γ k) (hγ k)

theorem levelDiscreteArray_admissible (kind : LevelTiltKind) (a : Rates) (γ : ℕ → ℝ)
    (hγ : ∀ k, kind.admissible (γ k)) (ha : kind.spatialAdmissible a)
    {step : DiscreteStep} (hstep : kind.discreteStep = some step) :
    LevelDiscreteArray.Admissible (tiltedLevelRates kind a γ hγ) step := by
  cases kind with
  | pureBirth => simp [LevelTiltKind.discreteStep] at hstep
  | bernoulli =>
    cases hstep
    exact fun k => tiltedRates_bernoulli_admissible a (hγ k) ha
  | geometric =>
    cases hstep
    exact zero_le_one

private theorem reference_step_mass (kind : LevelTiltKind) (a : Rates) {γ : ℝ}
    (hγ : kind.admissible γ) {step : DiscreteStep} (hstep : kind.discreteStep = some step)
    (x y : ℕ) : KilledDiscrete.mass (tiltedRates kind a γ hγ) step x y =
      (kind.eigenvalue (kind.natTime 1) γ)⁻¹ *
        (segmentProduct (fun k => (a.atSite k)⁻¹) (-kind.node γ) 0 y /
          segmentProduct (fun k => (a.atSite k)⁻¹) (-kind.node γ) 0 x) *
        KilledDiscrete.mass a step x y := by
  rw [← levelEigenfunction_eq_segmentProduct kind a γ y,
    ← levelEigenfunction_eq_segmentProduct kind a γ x]
  cases kind with
  | pureBirth => simp [LevelTiltKind.discreteStep] at hstep
  | bernoulli =>
    cases hstep
    simpa only [LevelTiltKind.natTime, LevelTiltKind.eigenvalue, KilledDiscrete.mass,
      pow_one, inv_inv] using bernoulliMass_tilt a hγ x y
  | geometric =>
    cases hstep
    simpa only [LevelTiltKind.natTime, LevelTiltKind.eigenvalue, KilledDiscrete.mass, pow_one]
      using geometricMass_tilt a hγ x y

private theorem reference_step_twoLevel (kind : LevelTiltKind) (b : Rates) {step : DiscreteStep}
    (hstep : kind.discreteStep = some step) : DiscreteTwoLevelLink b step := by
  cases kind with
  | pureBirth => simp [LevelTiltKind.discreteStep] at hstep
  | bernoulli => cases hstep; exact BernoulliCoupling.bernoulli_discreteTwoLevelLink b 1
  | geometric => cases hstep; exact proposition515_geometric_hasSum b zero_le_one

/-- The real one-step kernel on a fixed level. -/
def tiltedDiscreteRow (kind : LevelTiltKind) (a : Rates) (γ : ℕ → ℝ) (step : DiscreteStep)
    (n : ℕ) (x y : W n) : ℝ :=
  levelDiscreteRow a step (fun i => -kind.node (γ i.val))
    (fun i => kind.eigenvalue (kind.natTime 1) (γ i.val)) x y

private theorem tiltedDiscreteRow_at_one (kind : LevelTiltKind) (a : Rates) (γ : ℕ → ℝ)
    (hγ : ∀ k, kind.admissible (γ k)) {step : DiscreteStep} (hstep : kind.discreteStep = some step)
    (x y : W 1) : tiltedDiscreteRow kind a γ step 1 x y =
      KilledDiscrete.mass (tiltedLevelRates kind a γ hγ 0) step (x.val 0) (y.val 0) := by
  have hk : KilledDiscrete.killedMass a step x.val y.val = KilledDiscrete.mass a step (x.val 0) (y.val 0) := by
    cases kind with
    | pureBirth => simp [LevelTiltKind.discreteStep] at hstep
    | bernoulli =>
      cases hstep
      simp only [KilledDiscrete.killedMass, KilledDiscrete.SurvivesStep, x.property, y.property,
        and_self, ite_true, KilledDiscrete.independentMass, Fin.prod_univ_one]
    | geometric =>
      cases hstep
      rw [← KilledDiscrete.det_geometricMass a zero_le_one, Matrix.det_fin_one]
      rfl
  rw [tiltedDiscreteRow, levelDiscreteRow, levelWeight_one, levelWeight_one, Fin.prod_univ_one, hk]
  exact (reference_step_mass kind a (hγ 0) hstep (x.val 0) (y.val 0)).symm

/-- Proposition 6.14 for the elementary Bernoulli and geometric level
updates, after the exact scalar reference transformations. -/
theorem tiltedDiscreteRow_twoLevel (kind : LevelTiltKind) (a : Rates) (γ : ℕ → ℝ)
    (hγ : ∀ k, kind.admissible (γ k)) {step : DiscreteStep} (hstep : kind.discreteStep = some step)
    {n : ℕ} (y y' : W (n + 1)) (x' : W n) :
    HasSum (fun x : W n => levelGibbsLink a (fun i => -kind.node (γ i.val)) y x *
      tiltedDiscreteRow kind a γ step n x x' *
      discreteUpperMass (tiltedLevelRates kind a γ hγ n) step x x' y y')
        (tiltedDiscreteRow kind a γ step (n + 1) y y' *
          levelGibbsLink a (fun i => -kind.node (γ i.val)) y' x') := by
  have hb (k : ℕ) : (tiltedLevelRates kind a γ hγ n).atSite k =
      kind.rateScale (γ n) * (a.atSite k + -kind.node (γ n)) := by
    change (tiltedRates kind a (γ n) (hγ n)).atSite k = _
    rw [tiltedRates_atSite, rate_eq_scale_sub_node kind a (hγ n) k, sub_eq_add_neg]
  exact levelDiscrete_twoLevel_hasSum step (fun i => neg_nonneg.mpr (kind.node_nonpos (hγ i.val)))
    (fun i => kind.eigenvalue_pos (hγ i.val) _) (kind.rateScale_pos (hγ n)) hb
    (reference_step_mass kind a (hγ n) hstep) (reference_step_twoLevel kind _ hstep) y y' x'

/-- The actual level-dependent discrete array has the fixed-top Gibbs
intertwining for one time step, with no spectral distinctness hypothesis. -/
theorem tiltedDiscrete_gibbs_fibre_hasSum (kind : LevelTiltKind) (a : Rates) (γ : ℕ → ℝ)
    (hγ : ∀ k, kind.admissible (γ k)) (ha : kind.spatialAdmissible a)
    {step : DiscreteStep} (hstep : kind.discreteStep = some step)
    {n : ℕ} (y : W (n + 1)) (z : Array (n + 1)) :
    HasSum (fun q => levelGibbsFibre a (fun i => -kind.node (γ i.val)) y q *
      LevelDiscreteArray.mass (tiltedLevelRates kind a γ hγ) step q z)
        (tiltedDiscreteRow kind a γ step (n + 1) y (topRow z) *
          levelGibbsFibre a (fun i => -kind.node (γ i.val)) (topRow z) z) := by
  refine level_discrete_gibbs_fibre_step_hasSum a _ step
    (levelDiscreteArray_admissible kind a γ hγ ha hstep) _
    (fun i => neg_nonneg.mpr (kind.node_nonpos (hγ i))) (tiltedDiscreteRow kind a γ step) ?_
    (fun _ y y' x' => tiltedDiscreteRow_twoLevel kind a γ hγ hstep y y' x') y z
  intro x x'
  rw [tiltedDiscreteRow_at_one kind a γ hγ hstep, LevelDiscreteArray.mass_one]
  have hx : (topRow x).val 0 = x.val 0 0 := rfl
  have hx' : (topRow x').val 0 = x'.val 0 0 := rfl
  rw [hx, hx']
  cases step <;> rfl

private theorem unitStep_base_admissible (kind : LevelTiltKind) (a : Rates)
    (ha : kind.spatialAdmissible a) {step : DiscreteStep} (hstep : kind.discreteStep = some step) :
    step.admissible a := by
  cases kind with
  | pureBirth => simp [LevelTiltKind.discreteStep] at hstep
  | bernoulli =>
    cases hstep
    exact ⟨zero_le_one, (one_le_inv₀ a.upper_pos).mpr ha⟩
  | geometric =>
    cases hstep
    exact ⟨zero_le_one, by rw [one_mul]; exact ha⟩

private theorem unitStep_smallHalfPlane {kind : LevelTiltKind} {step : DiscreteStep}
    (hstep : kind.discreteStep = some step) {R : ℝ} (hR : kind = .geometric → R ≤ 1) :
    ∀ β, step = .geometric β → β * R ≤ 1 := by
  intro β hb
  subst step
  cases kind with
  | pureBirth => simp [LevelTiltKind.discreteStep] at hstep
  | bernoulli => simp [LevelTiltKind.discreteStep] at hstep
  | geometric =>
    have hβ : β = 1 := by simpa [LevelTiltKind.discreteStep, eq_comm] using hstep
    simpa only [hβ, one_mul] using hR rfl

                                                                        
theorem tiltedDiscreteRow_eq_levelRowKernel (kind : LevelTiltKind) (a : Rates) (γ : ℕ → ℝ)
    (ha : kind.spatialAdmissible a) {step : DiscreteStep} (hstep : kind.discreteStep = some step)
    {R : ℝ} {C : Contour} (hR : a.spread < R) (hC : RateContour a R C)
    (hgeom : kind = .geometric → R ≤ 1) {n : ℕ} (x y : W n) :
    (tiltedDiscreteRow kind a γ step n x y : ℂ) =
      levelRowKernel a C kind (kind.natTime 1) (fun i => γ i.val) x y := by
  have hsym : kind.symbol (kind.natTime 1) = step.symbol := by
    cases kind with
    | pureBirth => simp [LevelTiltKind.discreteStep] at hstep
    | bernoulli => cases hstep; funext z; simp [LevelTiltKind.symbol, LevelTiltKind.natTime, DiscreteStep.symbol]
    | geometric => cases hstep; funext z; simp [LevelTiltKind.symbol, LevelTiltKind.natTime, DiscreteStep.symbol]
  have hminor := KilledDiscrete.rowMinor_step (a.spread_nonneg.trans_lt hR) hC step
    (unitStep_base_admissible kind a ha hstep) (unitStep_smallHalfPlane hstep hgeom) x y
  have hY := levelAlternant_eq_branching_real a y (fun i => -kind.node (γ i.val))
  have hX := levelAlternant_eq_branching_real a x (fun i => -kind.node (γ i.val))
  unfold tiltedDiscreteRow levelDiscreteRow levelRowKernel
  dsimp only
  simp only [Complex.ofReal_neg] at hY hX
  rw [hsym, hminor, hY, hX]
  push_cast [levelWeight]
  rfl

end InhomogeneousModels
