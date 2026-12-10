module

public import InhomogeneousModels.LevelRowLaw
public import InhomogeneousModels.LevelDiscreteArrayPath

/-! The Bernoulli and geometric branches of Theorem 2.24. -/
@[expose] public section

open MeasureTheory
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels

theorem tiltedDiscreteRow_countingProbability (kind : LevelTiltKind)
    (a : Rates) (γ : ℕ → ℝ) (hγ : ∀ k, kind.admissible (γ k))
    (ha : kind.spatialAdmissible a) {step : DiscreteStep}
    (hstep : kind.discreteStep = some step) {n : ℕ} (x : W (n + 1)) :
    DetStructures.CountingProbability (tiltedDiscreteRow kind a γ step (n + 1) x) :=
  LevelGibbsEvolution.level_row_countingProbability a
    (fun i => neg_nonneg.mpr (kind.node_nonpos (hγ i.val)))
    (LevelDiscreteArray.mass (tiltedLevelRates kind a γ hγ) step)
    (LevelDiscreteArray.countingProbability _ step (levelDiscreteArray_admissible kind a γ hγ ha hstep))
    (tiltedDiscreteRow kind a γ step (n + 1))
    (tiltedDiscrete_gibbs_fibre_hasSum kind a γ hγ ha hstep) x

/-- The source process on the infinite array starts from the packed state
and uses the actual per-level affine rates at every time. -/
def Theorem224Discrete : Prop :=
  ∀ (kind : LevelTiltKind) (a : Rates) (γ : ℕ → ℝ) (hγ : ∀ k, kind.admissible (γ k)),
    kind.spatialAdmissible a → ∀ step, kind.discreteStep = some step →
    ∃ μ : Measure (ℕ → InfiniteArray),
      PackedArrayPathLaw (fun _ => LevelDiscreteArrayPath.transition (tiltedLevelRates kind a γ hγ) step) μ ∧
      (∃ R C, a.spread < R ∧ RateContour a R C ∧ (kind = .geometric → R ≤ 1)) ∧
      ∀ R C, a.spread < R → RateContour a R C → (kind = .geometric → R ≤ 1) →
        LevelRowConclusions kind a γ (fun s t => kind.natTime (t - s)) C μ

/-- The actual source row is Markov, with the corrected (15), for both of
the discrete update orders and every admissible sequence of level tilts. -/
theorem theorem224Discrete : Theorem224Discrete := by
  intro kind a γ hγ ha step hstep
  let b := tiltedLevelRates kind a γ hγ
  let hb := levelDiscreteArray_admissible kind a γ hγ ha hstep
  let μ := LevelDiscreteArrayPath.packedMeasure b step hb
  have hμ := LevelDiscreteArrayPath.packedMeasure_law b step hb
  refine ⟨μ, hμ, exists_levelTiltContour kind a ha, ?_⟩
  intro R C hR hC hgeom n
  have hQ := tiltedDiscreteRow_countingProbability kind a γ hγ ha hstep (n := n)
  have hformula := tiltedDiscreteRow_power_eq_levelRowKernel kind a γ hγ ha hstep hR hC hgeom
    (n := n + 1)
  constructor
  · intro t
    have ht : ∃ k : ℕ, kind.natTime k = t := by
      cases kind with
      | pureBirth => simp [LevelTiltKind.discreteStep] at hstep
      | bernoulli => exact ⟨t, rfl⟩
      | geometric => exact ⟨t, rfl⟩
    obtain ⟨k,rfl⟩ := ht
    exact stochastic_of_countingProbability (fun x => DetStructures.matrixPower_countingProbability hQ k x)
      (hformula k)
  · intro m times states htimes hzero
    let u : Fin (n + 1) → ℝ := fun i => -kind.node (γ i.val)
    have hu : ∀ i, 0 ≤ u i := fun i => neg_nonneg.mpr (kind.node_nonpos (hγ i.val))
    have hp : levelGibbsFibre a u (packedRow (n + 1)) =
        @delta (Array (n + 1)) ℝ (fun q z => Classical.propDecidable (q = z)) _ _ (packed (n + 1)) := by
      rw [levelGibbsFibre_packed a hu]
      ext z
      by_cases h : packed (n + 1) = z <;> simp [delta, h]
    have hs := LevelGibbsEvolution.packed_power_history_projection topRow (levelGibbsFibre a u)
      (levelGibbsFibre_countingProbability a hu) (levelGibbsFibre_support a u)
      (LevelDiscreteArray.mass b step) (LevelDiscreteArray.countingProbability b step hb)
      (tiltedDiscreteRow kind a γ step (n + 1))
      (tiltedDiscrete_gibbs_fibre_hasSum kind a γ hγ ha hstep)
      (packed (n + 1)) (packedRow (n + 1)) rfl hp times htimes.monotone states
    rw [levelRowHistory_of_arrayHistory hμ times htimes hzero states]
    refine (congrArg Complex.ofReal (Eq.trans ?_ hs)).trans ?_
    · apply tsum_congr
      intro z
      by_cases hz : (fun i => topRow (z i)) = states
      · simp only [hz, ite_true]
        rfl
      · simp only [hz, ite_false]
    · simp only [finiteHistoryWeight, Complex.ofReal_mul, Complex.ofReal_prod, hformula]

end InhomogeneousModels
