module

public import InhomogeneousModels.LevelRowLaw
public import InhomogeneousModels.LevelBirthArrayPath
public import InhomogeneousModels.LevelBirthGeneratorOne
public import InhomogeneousModels.LevelBirthGibbsEvolution
public import InhomogeneousModels.LevelBirthTwoLevel
public import InhomogeneousModels.LevelBirthRowForward

/-! The pure-birth branch of Theorem 2.24. The source's lower-level
Gibbs induction first intertwines the generators, then the real-time laws. -/
@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels

private theorem levelBirthWeight_one_eq_gauge (a : Rates) (γ : ℕ → ℝ) (x : W 1) :
    levelWeight a (fun i => γ i.val) x = levelRowGauge a (γ 0) x := by
  rw [levelWeight_one, levelRowGauge, Fin.prod_univ_one]
  rfl

private theorem tiltedBirthGenerator_at_one (a : Rates) (γ : ℕ → ℝ) (hγ : ∀ k, 0 ≤ γ k)
    (x y : Array 1) :
    LevelBirthArray.generator (tiltedLevelRates .pureBirth a γ hγ) x y =
      levelBirthGenerator a (fun i => γ i.val) (topRow x) (topRow y) := by
  rw [LevelBirthGenerator.generator_one]
  change birthKilledGenerator (tiltedRates .pureBirth a (γ 0) (hγ 0)) (topRow x) (topRow y) = _
  rw [birthKilledGenerator_tilt a (hγ 0), levelBirthGenerator, Fin.sum_univ_one,
    levelBirthWeight_one_eq_gauge, levelBirthWeight_one_eq_gauge, Nat.cast_one, one_mul]
  rfl

/-- The literal level-dependent clock array has the fixed-top
Vandermonde-normalized Gibbs intertwining at the generator. -/
theorem tiltedBirth_generator_gibbs_fibre_hasSum (a : Rates) (γ : ℕ → ℝ)
    (hγ : ∀ k, 0 ≤ γ k) {n : ℕ} (y : W (n + 1)) (z : Array (n + 1)) :
    HasSum (fun q => levelGibbsFibre a (fun i => γ i.val) y q *
      LevelBirthArray.generator (tiltedLevelRates .pureBirth a γ hγ) q z)
        (levelBirthGenerator a (fun i => γ i.val) y (topRow z) *
          levelGibbsFibre a (fun i => γ i.val) (topRow z) z) := by
  apply LevelBirthGenerator.level_birth_generator_gibbs_hasSum a
    (tiltedLevelRates .pureBirth a γ hγ) γ hγ
    (fun k => levelBirthGenerator a (fun i : Fin k => γ i.val))
    (tiltedBirthGenerator_at_one a γ hγ) _ y z
  intro k v v' x' hx'
  exact levelBirth_twoLevelGenerator_hasSum a (fun i => hγ i.val) v v' x' hx'

                                                                      
                                                                          
theorem tiltedBirth_gibbs_fibre_hasSum (a : Rates) (γ : ℕ → ℝ) (hγ : ∀ k, 0 ≤ γ k)
    (t : ℝ) (ht : 0 ≤ t) {n : ℕ} (y : W (n + 1)) (z : Array (n + 1)) :
    HasSum (fun q => levelGibbsFibre a (fun i => γ i.val) y q *
      LevelBirthArray.birth (tiltedLevelRates .pureBirth a γ hγ) t q z)
        (levelBirthRow a (fun i => γ i.val) t y (topRow z) *
          levelGibbsFibre a (fun i => γ i.val) (topRow z) z) := by
  let u : Fin (n + 1) → ℝ := fun i => γ i.val
  have hu : ∀ i, 0 ≤ u i := fun i => hγ i.val
  apply LevelBirthGibbsEvolution.birth_link_of_row_forward a
    (tiltedLevelRates .pureBirth a γ hγ) u (levelBirthGenerator a u)
    (tiltedBirth_generator_gibbs_fibre_hasSum a γ hγ) (levelBirthRow a u)
    (levelBirthRow_zero a hu) _ t ht y z
  intro s hs x w
  exact levelBirthRow_hasDerivAt_forward_of_finset a hu s hs x w _
    (fun v hv => mt (LevelBirthGibbsEvolution.mem_rowPredecessors v w).mpr hv)

theorem tiltedBirthRow_countingProbability (a : Rates) (γ : ℕ → ℝ)
    (hγ : ∀ k, 0 ≤ γ k) (t : ℝ) (ht : 0 ≤ t) {n : ℕ} (x : W (n + 1)) :
    DetStructures.CountingProbability (levelBirthRow a (fun i => γ i.val) t x) :=
  LevelGibbsEvolution.level_row_countingProbability a (fun i => hγ i.val)
    (LevelBirthArray.birth (tiltedLevelRates .pureBirth a γ hγ) t)
    (LevelBirthArray.birth_countingProbability _ t ht)
    (levelBirthRow a (fun i => γ i.val) t) (tiltedBirth_gibbs_fibre_hasSum a γ hγ t ht) x

/-- The source's packed pure-birth algorithm with a level shift on the actual
infinite array, and the positive row probability laws of (15). -/
def Theorem224Continuous : Prop :=
  ∀ (a : Rates) (γ : ℕ → ℝ) (hγ : ∀ k, 0 ≤ γ k),
    ∃ μ : Measure (ℝ≥0 → InfiniteArray),
      PackedArrayPathLaw (fun (_ : ℕ) (s t : ℝ≥0) =>
        LevelBirthArray.birth (tiltedLevelRates .pureBirth a γ hγ) (t - s : ℝ≥0)) μ ∧
      (∃ R C, 0 < R ∧ RateContour a R C) ∧
      ∀ R C, 0 < R → RateContour a R C →
        LevelRowConclusions .pureBirth a γ (fun s t => t - s) C μ

theorem theorem224Continuous : Theorem224Continuous := by
  intro a γ hγ
  let b := tiltedLevelRates .pureBirth a γ hγ
  let μ := LevelBirthArrayPath.packedMeasure b
  have hμ := LevelBirthArrayPath.packedMeasure_law b
  refine ⟨μ, hμ, ?_, ?_⟩
  · obtain ⟨R,C,hR,hC,_⟩ := exists_levelTiltContour .pureBirth a trivial
    exact ⟨R,C,a.spread_nonneg.trans_lt hR,hC⟩
  intro R C hR hC n
  let u : Fin (n + 1) → ℝ := fun i => γ i.val
  have hu : ∀ i, 0 ≤ u i := fun i => hγ i.val
  have hformula (t : ℝ≥0) := levelBirthRow_eq_levelRowKernel hR hC t u
  constructor
  · intro t
    exact stochastic_of_countingProbability
      (tiltedBirthRow_countingProbability a γ hγ t t.property) (hformula t)
  · intro m times states htimes hzero
    have hp : levelGibbsFibre a u (packedRow (n + 1)) =
        @delta (Array (n + 1)) ℝ (fun q z => Classical.propDecidable (q = z)) _ _ (packed (n + 1)) := by
      rw [levelGibbsFibre_packed a hu]
      ext z
      by_cases h : packed (n + 1) = z <;> simp [delta, h]
    let K (s t : ℝ≥0) := LevelBirthArray.birth b (t - s : ℝ≥0) (N := n + 1)
    let Q (s t : ℝ≥0) := levelBirthRow a u (t - s : ℝ≥0)
    have hs := LevelGibbsEvolution.packed_history_projection topRow (levelGibbsFibre a u)
      (levelGibbsFibre_countingProbability a hu) (levelGibbsFibre_support a u) K Q
      (fun s t _ => LevelBirthArray.birth_countingProbability b _ (t - s).property)
      (fun s t _ => tiltedBirth_gibbs_fibre_hasSum a γ hγ _ (t - s).property)
      (packed (n + 1)) (packedRow (n + 1)) rfl hp times htimes.monotone hzero states
    rw [levelRowHistory_of_arrayHistory hμ times htimes hzero states]
    refine (congrArg Complex.ofReal (Eq.trans ?_ hs)).trans ?_
    · apply tsum_congr
      intro z
      by_cases hz : (fun i => topRow (z i)) = states
      · simp only [hz, ite_true]
        rfl
      · simp only [hz, ite_false]
    · simp only [finiteHistoryWeight, Q, Complex.ofReal_mul, Complex.ofReal_prod, hformula]
      rfl

end InhomogeneousModels
