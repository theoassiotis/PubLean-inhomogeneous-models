module

public import InhomogeneousModels.ConditionedSeparationCore
public import InhomogeneousModels.ConditionedSurvivalAlgebra

/-! The path-level comparison (103) on the scalar endpoint powers used in
the permutation expansion of (102). -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Topology ENNReal
open Filter Set MeasureTheory

namespace InhomogeneousModels.ConditionedSeparation

open ConditionedDiscrete ConditionedSurvival

/-- The exact scalar endpoint transition appearing in the independent law. -/
def endpointKernel (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (t : ℕ) (i : Fin n) : ℕ → ℕ → ℝ :=
  DetStructures.matrixPower (scalar a kind (γ i) (hγ i)) t

theorem endpointKernel_probability (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (t : ℕ) (i : Fin n) (x : ℕ) : DetStructures.CountingProbability (endpointKernel a kind γ hγ t i x) :=
  DetStructures.matrixPower_countingProbability (hp i) t x

/-- The product of scalar powers is exactly the one-time marginal of the
actual independent path law, including arbitrary permuted starting sites. -/
theorem independentMeasure_map_endpointLaw (a : Rates) (kind : Kind) {n : ℕ} (γ : Fin n → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (t : ℕ) (x : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    (independentMeasure a kind γ hγ hp (fun i => x (σ i))).map (fun ω => ω t) =
      endpointLaw (endpointKernel a kind γ hγ t) (endpointKernel_probability a kind γ hγ hp t) x σ := by
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton _)]
  change DetStructures.Path.trajectoryMeasure (independentMass a kind γ hγ)
    (independentMass_probability a kind γ hγ hp) (fun i => x (σ i)) {ω | ω t = y} = _
  rw [DetStructures.Path.trajectoryMeasure_marginal, DetStructures.Path.ennPower_eq_ofReal_matrixPower _
    (independentMass_probability a kind γ hγ hp), independentPower_ofReal a kind γ hγ hp,
    endpointLaw_singleton]
  unfold permutedMass
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (endpointKernel_probability a kind γ hγ hp t i _).1 _)]
  rfl

/-- An exact path-order limit supplies the endpoint bad-event limit needed
for the finite adjacent-pair reduction. -/
theorem endpointBad_tendsto_of_pathOrder (a : Rates) (kind : Kind) (γ : Fin 2 → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (x : Fin 2 → ℕ)
    (horder : Tendsto (fun t => (independentMeasure a kind γ hγ hp x).real (OrderedAt t)) atTop (𝓝 1)) :
    Tendsto (fun t => (endpointLaw (endpointKernel a kind γ hγ t)
      (endpointKernel_probability a kind γ hγ hp t) x 1).real {y | y 1 ≤ y 0}) atTop (𝓝 0) := by
  let G : Set (Fin 2 → ℕ) := {y | y 0 < y 1}
  let M (t : ℕ) := endpointLaw (endpointKernel a kind γ hγ t)
    (endpointKernel_probability a kind γ hγ hp t) x 1
  have hG : MeasurableSet G := (Set.to_countable G).measurableSet
  have hmap (t : ℕ) : M t = (independentMeasure a kind γ hγ hp x).map (fun ω => ω t) := by
    symm
    simpa only [Equiv.Perm.one_apply] using independentMeasure_map_endpointLaw a kind γ hγ hp t x 1
  have hgood (t : ℕ) : (M t).real G = (independentMeasure a kind γ hγ hp x).real (OrderedAt t) := by
    rw [hmap, Measure.real, Measure.map_apply (measurable_pi_apply t) hG]
    rfl
  have hbad : Gᶜ = {y | y 1 ≤ y 0} := by
    ext y
    change (¬ y 0 < y 1) ↔ _
    exact not_lt
  have he (t : ℕ) : (M t).real {y | y 1 ≤ y 0} = 1 - (independentMeasure a kind γ hγ hp x).real (OrderedAt t) := by
    rw [← hbad, measureReal_compl hG, hgood]
    have hprob : IsProbabilityMeasure (M t) := by unfold M; infer_instance
    rw [probReal_univ]
  change Tendsto (fun t => (M t).real {y | y 1 ≤ y 0}) atTop (𝓝 0)
  simp_rw [he]
  simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub horder

end InhomogeneousModels.ConditionedSeparation
