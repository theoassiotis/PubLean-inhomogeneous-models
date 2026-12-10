module

public import InhomogeneousModels.ConditionedSeparationBernoulli
public import InhomogeneousModels.ConditionedSeparationGeometric
public import InhomogeneousModels.ConditionedSeparationEndpoints
public import InhomogeneousModels.ConditionedEndpointOrder

/-! Section 8's discrete separation on the full arbitrary-start endpoint
products used in the signed permutation expansion of Proposition 8.1. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ENNReal
open Filter Set MeasureTheory

namespace InhomogeneousModels.ConditionedSeparation

open ConditionedDiscrete ConditionedSurvival

/-- The exact adjacent-particle parameter hypotheses (17) and (18). -/
def PairGap (a : Rates) : Kind → ℝ → ℝ → Prop
  | .bernoulli, γ₀, γ₁ => γ₁ / γ₀ < (1 - a.upper) / (1 - a.lower)
  | .geometric, γ₀, γ₁ => (1 + a.upper) / (1 + a.lower) < γ₁ / γ₀

/-- Select exactly the adjacent slots `i` and `i+1` without permuting their
transition parameters. -/
def adjacentEmbedding {n : ℕ} (i : Fin n) : Fin 2 ↪ Fin (n + 1) where
  toFun j := ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

@[simp] theorem adjacentEmbedding_zero {n : ℕ} (i : Fin n) :
    adjacentEmbedding i 0 = i.castSucc := by
  apply Fin.ext
  exact Nat.add_zero i.val

@[simp] theorem adjacentEmbedding_one {n : ℕ} (i : Fin n) : adjacentEmbedding i 1 = i.succ := by
  apply Fin.ext
  rfl

/-- The two-particle bad-order probability tends to zero on the factorized
endpoint law of the actual tilted transition powers. -/
theorem endpointBad_tendsto (a : Rates) (kind : Kind) (γ : Fin 2 → ℝ)
    (hγ : ∀ i, kind.levelKind.admissible (γ i)) (hp : ScalarProbability a kind γ hγ)
    (hgap : PairGap a kind (γ 0) (γ 1)) (x : Fin 2 → ℕ) :
    Tendsto (fun t => (endpointLaw (endpointKernel a kind γ hγ t)
      (endpointKernel_probability a kind γ hγ hp t) x 1).real {y | y 1 ≤ y 0}) atTop (𝓝 0) := by
  apply endpointBad_tendsto_of_pathOrder a kind γ hγ hp x
  cases kind with
  | bernoulli => exact bernoulli_order_tendsto a γ hγ hp hgap x
  | geometric => exact geometric_order_tendsto a γ hγ hgap x

/-- Strict ordering has probability tending to one under the actual
independent endpoint law, for every permutation of the starting sites. -/
theorem discrete_orderedProbability_tendsto (a : Rates) (kind : Kind) {n : ℕ}
    (γ : Fin (n + 1) → ℝ) (hγ : ∀ i, kind.levelKind.admissible (γ i))
    (hp : ScalarProbability a kind γ hγ)
    (hgap : ∀ i : Fin n, PairGap a kind (γ i.castSucc) (γ i.succ))
    (x : Fin (n + 1) → ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    Tendsto (fun t => orderedProbability (endpointKernel a kind γ hγ t) x σ) atTop (𝓝 1) := by
  let P := endpointKernel a kind γ hγ
  let p := endpointKernel_probability a kind γ hγ hp
  simp_rw [orderedProbability_eq_measure _ (p _)]
  apply measure_ordered_tendsto_one (fun t => endpointLaw (P t) (p t) x σ) (fun _ => inferInstance)
  intro i
  let e := adjacentEmbedding i
  let γ' := fun j => γ (e j)
  let hγ' : ∀ j, kind.levelKind.admissible (γ' j) := fun j => hγ (e j)
  let hp' : ScalarProbability a kind γ' hγ' := fun j => hp (e j)
  let x' := fun j => x (σ (e j))
  have hg : PairGap a kind (γ' 0) (γ' 1) := by simpa only [γ', e, adjacentEmbedding_zero, adjacentEmbedding_one] using hgap i
  have hy : Measurable (fun (y : Fin (n + 1) → ℕ) (j : Fin 2) => y (e j)) :=
    Measurable.of_eval (fun j => measurable_pi_apply (e j))
  have hA : MeasurableSet {y : Fin 2 → ℕ | y 1 ≤ y 0} := (Set.to_countable _).measurableSet
  have hmap (t : ℕ) : (endpointLaw (P t) (p t) x σ).real {y | y i.succ ≤ y i.castSucc} =
      (endpointLaw (endpointKernel a kind γ' hγ' t) (endpointKernel_probability a kind γ' hγ' hp' t) x' 1).real
        {y | y 1 ≤ y 0} := by
    have hlaw : (endpointLaw (P t) (p t) x σ).map (fun (y : Fin (n + 1) → ℕ) (j : Fin 2) => y (e j)) =
        endpointLaw (endpointKernel a kind γ' hγ' t) (endpointKernel_probability a kind γ' hγ' hp' t) x' 1 :=
      endpointLaw_map_embedding (P t) (p t) x σ e
    have hset : (fun (y : Fin (n + 1) → ℕ) (j : Fin 2) => y (e j)) ⁻¹'
        {y | y 1 ≤ y 0} = {y | y i.succ ≤ y i.castSucc} := by
      ext y
      simp only [mem_ofPred_eq, mem_preimage, e, adjacentEmbedding_zero, adjacentEmbedding_one]
    rw [Measure.real, Measure.real, ← hlaw, Measure.map_apply hy hA, hset]
  simp_rw [hmap]
  exact endpointBad_tendsto a kind γ' hγ' hp' hg x'

/-- Equation (103) at the row level for the source Bernoulli parameters. -/
theorem bernoulli_orderedProbability_tendsto (a : Rates) {n : ℕ}
    (γ : Fin (n + 1) → ℝ) (hγ : ∀ i, Kind.bernoulli.levelKind.admissible (γ i))
    (hp : ScalarProbability a .bernoulli γ hγ)
    (hgap : ∀ i : Fin n, γ i.succ / γ i.castSucc < (1 - a.upper) / (1 - a.lower))
    (x : Fin (n + 1) → ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    Tendsto (fun t => orderedProbability (endpointKernel a .bernoulli γ hγ t) x σ) atTop (𝓝 1) :=
  discrete_orderedProbability_tendsto a .bernoulli γ hγ hp hgap x σ

/-- Equation (103) at the row level for the source geometric parameters. -/
theorem geometric_orderedProbability_tendsto (a : Rates) {n : ℕ}
    (γ : Fin (n + 1) → ℝ) (hγ : ∀ i, Kind.geometric.levelKind.admissible (γ i))
    (hgap : ∀ i : Fin n, (1 + a.upper) / (1 + a.lower) < γ i.succ / γ i.castSucc)
    (x : Fin (n + 1) → ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    Tendsto (fun t => orderedProbability (endpointKernel a .geometric γ hγ t) x σ) atTop (𝓝 1) :=
  discrete_orderedProbability_tendsto a .geometric γ hγ (geometric_scalarProbability a γ hγ) hgap x σ

end InhomogeneousModels.ConditionedSeparation
