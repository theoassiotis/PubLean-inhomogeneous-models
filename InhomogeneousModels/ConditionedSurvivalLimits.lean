module

public import InhomogeneousModels.ConditionedDoob
public import InhomogeneousModels.ConditionedDrift
public import InhomogeneousModels.ConditionedSeparation
public import InhomogeneousModels.ConditionedDiscreteDeterminant
public import InhomogeneousModels.ConditionedBirthGaugeDeterminant

/-! Proposition 8.1. The exact finite-time killed laws are the determinant
expansion of the paper. The signed expansion with permuted starts has
the limit (102) by the actual endpoint order limits (103). -/
@[expose] public section

open Filter
open scoped BigOperators Topology NNReal
noncomputable section

namespace InhomogeneousModels.ConditionedSurvival

/-- (102) for discrete survival sums, before taking the decreasing limit
of the source path events. -/
theorem discrete_killedSum_tendsto (a : Rates) (kind : ConditionedDiscrete.Kind)
    {n : ℕ} (γ : Fin (n+1) → ℝ) (hγ : ∀ i, kind.levelKind.admissible (γ i))
    (hp : ConditionedDiscrete.ScalarProbability a kind γ hγ)
    (hgap : DriftSeparation a kind.levelKind γ) (x : W (n+1)) :
    Tendsto (fun t : ℕ => ∑' y : W (n+1), kernelPower (fun z w : W (n+1) =>
      ConditionedDiscrete.killedMass a kind γ hγ z.val w.val) t x y) atTop
      (𝓝 (survivalRatio (fun i => levelEigenfunction kind.levelKind a (γ i)) x.val)) := by
  let h := fun i => levelEigenfunction kind.levelKind a (γ i)
  let c := fun t i => (kind.eigenvalue t (γ i))⁻¹
  let T := ConditionedDiscrete.baseTimeMass a kind
  let P := ConditionedSeparation.endpointKernel a kind γ hγ
  have hP (t i x y) : P t i x y = c t i * (h i y / h i x) * T t x y := by
    simpa only [P, T, c, h, ConditionedSeparation.endpointKernel,
      ConditionedDiscrete.baseTimeMass, ConditionedDiscrete.kernelPower_eq_matrixPower] using
        ConditionedDiscrete.scalarMatrixPower_gauge a kind (hγ i) t x y
  have ho (σ : Equiv.Perm (Fin (n+1))) :
      Tendsto (fun t => orderedProbability (P t) x.val σ) atTop (𝓝 1) := by
    apply ConditionedSeparation.discrete_orderedProbability_tendsto a kind γ hγ hp _ x.val σ
    cases kind with
    | bernoulli => exact hgap
    | geometric => exact hgap
  have he (t : ℕ) (y : W (n+1)) :
      kernelPower (fun z w : W (n+1) => ConditionedDiscrete.killedMass a kind γ hγ z.val w.val) t x y =
        (∏ i, c t i) * (potential h y.val / potential h x.val) *
         (Matrix.of (fun i j : Fin (n+1) => T t (x.val i) (y.val j))).det := by
    rw [ConditionedDiscrete.killedPower_gauge, ConditionedDiscrete.multiplier_eq_inverse_c,
      ConditionedDiscrete.baseKilledPower_eq_det]
    rfl
  simp_rw [he]
  exact survival_tendsto_ratio h (fun i u => (levelEigenfunction_pos kind.levelKind a (hγ i) u).ne')
    c T P hP (ConditionedSeparation.endpointKernel_probability a kind γ hγ hp) x.val ho

/-- Continuous determinant expansion with the order limit supplied explicitly.
The parameter filter may be a sequence of natural horizons or all times. -/
theorem birth_killedSum_tendsto_of_order {τ : Type*} {l : Filter τ}
    (time : τ → ℝ≥0) (a : Rates) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i)) (x : W n)
    (horder : ∀ σ, Tendsto (fun t => orderedProbability
      (fun i => levelTiltMass .pureBirth a (γ i) (hγ i) (time t)) x.val σ) l (𝓝 1)) :
    Tendsto (fun t => ∑' y : W n, ConditionedBirth.killedMass
      (ConditionedBirth.tiltedFamily a γ hγ) (time t) x y) l
      (𝓝 (survivalRatio (fun i => levelEigenfunction .pureBirth a (γ i)) x.val)) := by
  let h := fun i => levelEigenfunction .pureBirth a (γ i)
  let c := fun t i => (LevelTiltKind.pureBirth.eigenvalue (time t) (γ i))⁻¹
  let T := fun t => levelBaseMass .pureBirth a (time t)
  let P := fun t i => levelTiltMass .pureBirth a (γ i) (hγ i) (time t)
  have hp (t i x) : DetStructures.CountingProbability (P t i x) :=
    ⟨birthMass_nonneg _ _ _, (birthMass_hasSum _ _ _).summable, (birthMass_hasSum _ _ _).tsum_eq⟩
  simp_rw [ConditionedBirth.killedMass_tilt_eq_det a γ hγ (time _) x]
  exact survival_tendsto_ratio h (fun i u => (levelEigenfunction_pos .pureBirth a (hγ i) u).ne')
    c T P (fun t i u v => proposition63_mass .pureBirth a (hγ i) (time t) u v) hp x.val horder

end InhomogeneousModels.ConditionedSurvival
