module

public import InhomogeneousModels.ConditionedBirthForever
public import InhomogeneousModels.ConditionedBirthSeparationEndpoints
public import InhomogeneousModels.ConditionedSurvivalLimits
public import InhomogeneousModels.EdgeIntervalAdapters

/-! The pure-birth survival probability and the transition identified in
§8, including the scalar contour prescription of (15). -/
@[expose] public section

open Filter MeasureTheory
open scoped Topology NNReal BigOperators
noncomputable section

namespace InhomogeneousModels

open ConditionedBirth

/-- Equation (102), as the probability of the actual all-real-times event. -/
theorem conditionedBirth_survivalProbability_eq (a : Rates) {n : ℕ}
    (γ : Fin (n+1) → ℝ) (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i))
    (hgap : ConditionedSurvival.DriftSeparation a .pureBirth γ) (x : W (n+1)) :
    (actualMeasure (tiltedFamily a γ hγ) x).real (ForeverEvent (n+1)) =
      ConditionedSurvival.survivalRatio
        (fun i => levelEigenfunction .pureBirth a (γ i)) x.val := by
  apply forever_probability_eq_of_tendsto
  have h := ConditionedSurvival.birth_killedSum_tendsto_of_order (fun t : ℕ => (t : ℝ≥0))
    a γ hγ x (fun σ => ConditionedBirthSeparation.tilted_orderedProbability_nat_tendsto
      a γ hγ hgap x.val σ)
  simpa only [NNReal.coe_natCast] using h

private theorem birth_negativeNode_strictMono (a : Rates) {n : ℕ}
    (γ : Fin (n+1) → ℝ) (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i))
    (hgap : ConditionedSurvival.DriftSeparation a .pureBirth γ) :
    StrictMono (fun i => -LevelTiltKind.pureBirth.node (γ i)) :=
  ConditionedSurvival.strictMono_negativeNode a .pureBirth γ hγ hgap (by simp)

/-- Proposition 8.3 for the actual continuous path measure. -/
theorem conditionedBirth_survivalProbability_pos (a : Rates) {n : ℕ}
    (γ : Fin (n+1) → ℝ) (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i))
    (hgap : ConditionedSurvival.DriftSeparation a .pureBirth γ) (x : W (n+1)) :
    0 < (actualMeasure (tiltedFamily a γ hγ) x).real (ForeverEvent (n+1)) := by
  rw [conditionedBirth_survivalProbability_eq a γ hγ hgap]
  exact ConditionedSurvival.survivalRatio_pos a .pureBirth γ hγ
    (birth_negativeNode_strictMono a γ hγ hgap) x

private theorem birth_rowMinor_contour_eq {a : Rates} {C D : Contour}
    (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (hD : ∀ k, (a.atSite k : ℂ) ∈ D.inside)
    (t : ℝ≥0) {n : ℕ} (x y : W n) :
    rowMinor a C (birthSymbol t) x y = rowMinor a D (birthSymbol t) x y := by
  unfold rowMinor
  congr 1
  ext i j
  have h := toeplitz_packedSymbol_scalarContour_eq hC hD [] [] (t : ℝ)
    (by simp [geometricPoles]) (x.val i) (y.val j)
  have he : packedSymbol [] [] (t : ℝ) = birthSymbol t := by
    funext z
    simp [packedSymbol, birthSymbol]
  rwa [he] at h

/-- The positive-survival transform of the killed pure-birth law is (15)
on every contour enclosing the source rates. -/
theorem conditionedBirth_transform_eq_levelRowKernel (a : Rates) {n : ℕ}
    (γ : Fin (n+1) → ℝ) (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i))
    (hgap : ConditionedSurvival.DriftSeparation a .pureBirth γ)
    (C : Contour) (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (t : ℝ≥0) (x y : W (n+1)) :
    ((killedMass (tiltedFamily a γ hγ) t x y *
      ((actualMeasure (tiltedFamily a γ hγ) y).real (ForeverEvent (n+1)) /
        (actualMeasure (tiltedFamily a γ hγ) x).real (ForeverEvent (n+1))) : ℝ) : ℂ) =
      levelRowKernel a C .pureBirth t γ x y := by
  obtain ⟨D, _, hD, _⟩ := exists_newtonContour_at_zero a 1 zero_lt_one
  rw [conditionedBirth_survivalProbability_eq a γ hγ hgap,
    conditionedBirth_survivalProbability_eq a γ hγ hgap]
  push_cast
  rw [killedMass_tilt_eq_rowMinor zero_lt_one hD γ hγ t x y,
    birth_rowMinor_contour_eq hD.2 hC t x y]
  have h := ConditionedSurvival.gauge_mul_survivalRatio_eq_levelRowKernel a C .pureBirth t γ hγ
    (birth_negativeNode_strictMono a γ hγ hgap) x y
  simpa only [ConditionedBirth.potential, ConditionedSurvival.potential, LevelTiltKind.symbol,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_prod, Complex.ofReal_inv] using h

theorem conditionedBirth_endpoint_eq_levelRowKernel (a : Rates) {n : ℕ}
    (γ : Fin (n+1) → ℝ) (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i))
    (hgap : ConditionedSurvival.DriftSeparation a .pureBirth γ)
    (C : Contour) (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (t : ℝ≥0) (x y : W (n+1)) :
    ((foreverConditionedMeasure (tiltedFamily a γ hγ) x).real
      {ω | DetStructures.Path.timeState t ω = y.val} : ℂ) =
      levelRowKernel a C .pureBirth t γ x y := by
  rw [foreverConditionedMeasure_endpoint (tiltedFamily a γ hγ) t t.property x y]
  exact conditionedBirth_transform_eq_levelRowKernel a γ hγ hgap C hC t x y

end InhomogeneousModels
