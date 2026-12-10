module

public import InhomogeneousModels.ConditionedDiscreteForever
public import InhomogeneousModels.ConditionedDiscreteDeterminantContour
public import InhomogeneousModels.ConditionedSurvivalLimits

/-! Theorem 2.28 for the Bernoulli and geometric walks. All conditioning
is on the infinite path event for the actual independent trajectories. -/
@[expose] public section

open Filter MeasureTheory Preorder
open scoped Topology BigOperators
noncomputable section

namespace InhomogeneousModels

open ConditionedDiscrete

/-- Equation (102), as the probability of the literal infinite event. -/
theorem conditionedDiscrete_survivalProbability_eq (a : Rates) (kind : Kind) {n : ℕ}
    (γ : Fin (n+1) → ℝ) (hγ : ∀ i, kind.levelKind.admissible (γ i))
    (hp : ScalarProbability a kind γ hγ)
    (hgap : ConditionedSurvival.DriftSeparation a kind.levelKind γ) (x : W (n+1)) :
    survivalProbability a kind γ hγ hp x =
      ConditionedSurvival.survivalRatio
        (fun i => levelEigenfunction kind.levelKind a (γ i)) x.val := by
  have h := finiteSurvivalProbability_tendsto a kind γ hγ hp x
  simp_rw [finiteSurvivalProbability_eq_sum a kind γ hγ hp] at h
  exact tendsto_nhds_unique h (ConditionedSurvival.discrete_killedSum_tendsto a kind γ hγ hp hgap x)

private theorem discrete_negativeNode_strictMono (a : Rates) (kind : Kind) {n : ℕ}
    (γ : Fin (n+1) → ℝ) (hγ : ∀ i, kind.levelKind.admissible (γ i))
    (hp : ScalarProbability a kind γ hγ)
    (hgap : ConditionedSurvival.DriftSeparation a kind.levelKind γ) :
    StrictMono (fun i => -kind.levelKind.node (γ i)) := by
  apply ConditionedSurvival.strictMono_negativeNode a kind.levelKind γ hγ hgap
  cases kind with
  | bernoulli =>
    intro _
    exact ConditionedSeparation.bernoulli_upper_le_one_of_scalarProbability a (hγ 0) (hp 0)
  | geometric => simp only [Kind.levelKind, reduceCtorEq, false_implies]

/-- Proposition 8.3 for the actual discrete path law. -/
theorem conditionedDiscrete_survivalProbability_pos (a : Rates) (kind : Kind) {n : ℕ}
    (γ : Fin (n+1) → ℝ) (hγ : ∀ i, kind.levelKind.admissible (γ i))
    (hp : ScalarProbability a kind γ hγ)
    (hgap : ConditionedSurvival.DriftSeparation a kind.levelKind γ) (x : W (n+1)) :
    0 < survivalProbability a kind γ hγ hp x := by
  rw [conditionedDiscrete_survivalProbability_eq a kind γ hγ hp hgap]
  exact ConditionedSurvival.survivalRatio_pos a kind.levelKind γ hγ
    (discrete_negativeNode_strictMono a kind γ hγ hp hgap) x

/-- (15) after conditioning on the literal infinite event. The contour
input is a scalar identity only, independently checked for source contours. -/
theorem conditionedDiscrete_endpoint_eq_levelRowKernel (a : Rates) (kind : Kind) {n : ℕ}
    (γ : Fin (n+1) → ℝ) (hγ : ∀ i, kind.levelKind.admissible (γ i))
    (hp : ScalarProbability a kind γ hγ)
    (hgap : ConditionedSurvival.DriftSeparation a kind.levelKind γ)
    (C : Contour) (t : ℕ) (hscalar : ScalarContourEquality a kind C t)
    (x y : W (n+1)) :
    ((conditionedMeasure a kind γ hγ hp x).real {ω | ω t=y.val} : ℂ) =
      levelRowKernel a C kind.levelKind (kind.time t) γ x y := by
  rw [measureReal_def, conditionedMeasure_endpoint,
    conditionedDiscrete_survivalProbability_eq a kind γ hγ hp hgap,
    conditionedDiscrete_survivalProbability_eq a kind γ hγ hp hgap,
    ConditionedDiscrete.killedPower_gauge, ConditionedDiscrete.multiplier_eq_inverse_c]
  push_cast
  rw [baseKilledPower_coe_eq_rowMinor a kind C t hscalar]
  have h := ConditionedSurvival.gauge_mul_survivalRatio_eq_levelRowKernel
    a C kind.levelKind (kind.time t) γ hγ
    (discrete_negativeNode_strictMono a kind γ hγ hp hgap) x y
  cases kind <;> simpa only [Kind.levelKind, Kind.time, Kind.eigenvalue,
    ConditionedDiscrete.potential, ConditionedSurvival.potential,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_prod, Complex.ofReal_inv,
    mul_div_assoc] using h


                                                                         
                                                                      
                        
def Theorem228Discrete : Prop :=
  ∀ (n : ℕ) (a : Rates) (kind : Kind) (γ : Fin (n+1) → ℝ)
      (hγ : ∀ i, kind.levelKind.admissible (γ i))
      (hp : ScalarProbability a kind γ hγ),
    ConditionedSurvival.DriftSeparation a kind.levelKind γ →
    (∃ C : Contour, (∀ k, (a.atSite k : ℂ) ∈ C.inside) ∧
      (kind = .geometric → (-1 : ℂ) ∈ C.outside)) ∧
    (∀ x : W (n+1), 0 < survivalProbability a kind γ hγ hp x ∧
      IsProbabilityMeasure (conditionedMeasure a kind γ hγ hp x)) ∧
    ∀ (C : Contour), (∀ k, (a.atSite k : ℂ) ∈ C.inside) →
      (kind = .geometric → (-1 : ℂ) ∈ C.outside) →
      (∀ (t : ℕ) (x y : W (n+1)),
        ((conditionedMeasure a kind γ hγ hp x).real {ω | ω t=y.val} : ℂ) =
          levelRowKernel a C kind.levelKind (kind.time t) γ x y) ∧
      ∀ (x y z : W (n+1)) (m d : ℕ) (A : Set (Finset.Iic m → Fin (n+1) → ℕ)),
        (∀ v ∈ A, v ⟨m, Finset.mem_Iic.mpr le_rfl⟩=y.val) →
        ((conditionedMeasure a kind γ hγ hp x).real
            {ω | frestrictLe m ω ∈ A ∧ ω (m+d)=z.val} : ℂ) =
          ((conditionedMeasure a kind γ hγ hp x).real (frestrictLe m ⁻¹' A) : ℂ) *
            levelRowKernel a C kind.levelKind (kind.time d) γ y z

theorem theorem228Discrete : Theorem228Discrete := by
  intro n a kind γ hγ hp hgap
  have hpos := conditionedDiscrete_survivalProbability_pos a kind γ hγ hp hgap
  refine ⟨?_, fun x => ⟨hpos x, conditionedMeasure_probability a kind γ hγ hp x (hpos x)⟩, ?_⟩
  · obtain ⟨C,hC,_,hneg,_⟩ := exists_scalarContourEquality a kind
    exact ⟨C,hC.2,fun _ => hneg⟩
  · intro C hC hgeom
    have hs (t : ℕ) := scalarContourEquality_of_sourceContour a kind C hC hgeom t
    have hk (t : ℕ) (x y : W (n+1)) := conditionedDiscrete_endpoint_eq_levelRowKernel
      a kind γ hγ hp hgap C t (hs t) x y
    refine ⟨hk, ?_⟩
    intro x y z m d A hA
    have ht : (foreverTransition a kind γ hγ hp d y z : ℂ) =
        levelRowKernel a C kind.levelKind (kind.time d) γ y z := by
      rw [← hk d y z, measureReal_def, conditionedMeasure_endpoint]
      rfl
    rw [← ht, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal
      (conditionedMeasure_pinnedPrefix a kind γ hγ hp x y z m d A hA (hpos y))

end InhomogeneousModels
