import ComparatorChecks.Objects
import InhomogeneousModels.Edges
import InhomogeneousModels.LevelRowLaw
import InhomogeneousModels.LevelDiscreteArrayPath
import InhomogeneousModels.LevelBirthArrayPath
import InhomogeneousModels.ConditionedDiscreteForever
import InhomogeneousModels.ConditionedDiscreteDeterminantContour
import InhomogeneousModels.ConditionedDrift
import InhomogeneousModels.ConditionedBirthForeverFDD
import InhomogeneousModels.ConditionedBirthSeparationPathLaws
import InhomogeneousModels.GraphDualitySourceMass
import InhomogeneousModels.HeightDualityBirthPathConsequences
import InhomogeneousModels.HeightDualityDiscretePath
import InhomogeneousModels.HeightDualityEnvironment
import InhomogeneousModels.HeightDualityMeasurable
import InhomogeneousModels.AztecShuffleTower
import InhomogeneousModels.Theorem250Statement

import InhomogeneousModels.Theorem29
import InhomogeneousModels.DiscreteRowLaw
import InhomogeneousModels.BesselTheorem
import InhomogeneousModels.Theorem224
import InhomogeneousModels.Theorem228
import InhomogeneousModels.EdgeTheorems
import InhomogeneousModels.GraphDualityTheorem
import InhomogeneousModels.Theorem244
import InhomogeneousModels.Theorem248
import InhomogeneousModels.Theorem250

open InhomogeneousModels Filter MeasureTheory ProbabilityTheory Set Preorder
open InhomogeneousModels.BesselPointProcess InhomogeneousModels.BesselRateLimit
open InhomogeneousModels.BesselKernelLimit InhomogeneousModels.ConditionedDiscrete
open InhomogeneousModels.ConditionedBirth InhomogeneousModels.AztecGeometry
open InhomogeneousModels.AztecParticle InhomogeneousModels.BridgeScalar
open InhomogeneousModels.HeightDuality InhomogeneousModels.AztecShuffle
open scoped NNReal Topology BigOperators

noncomputable section

namespace ComparatorChecks

                                                      
theorem theorem29 :
  ∀ (a : Rates) (α β : List ℝ) (t : ℝ≥0),
    (∀ r ∈ α, BernoulliBound a r) → (∀ r ∈ β, GeometricBound a r) →
    ∃ μ : Measure InfiniteArray,
      IsProbabilityMeasure μ ∧
      (∀ (N : ℕ) (z : Array N),
        (μ {y | y.truncate N = z}).toReal = packedTerminalMass a α β t z) ∧
      (∃ outer inner, CorrelationContours a outer inner {r | r ∈ α} {r | r ∈ β}) ∧
      ∀ (outer inner : Contour),
        CorrelationContours a outer inner {r | r ∈ α} {r | r ∈ β} →
        ∀ (m : ℕ) (sites : Fin (m + 1) → ArraySite), Function.Injective sites →
          ((μ {z | ∀ i, arrayOccupies z (sites i)}).toReal : ℂ) =
            Matrix.det (fun i j => packedKernel a outer inner (packedSymbol α β t)
              (sites i) (sites j)) := by
  exact InhomogeneousModels.theorem29

/-- Theorem 2.14, arbitrary admissible mixed discrete schedule. -/
theorem theorem214Discrete :
  ∀ (a : Rates) (steps : ℕ → DiscreteStep),
    (∀ k, (steps k).admissible a) →
    ∃ μ : Measure (ℕ → InfiniteArray),
      PackedArrayPathLaw (fun _ => arrayDiscrete a steps) μ ∧
      ∀ horizon : ℕ,
        let good := fun outer inner => CorrelationContours a outer inner
          (bernoulliParameters steps 0 horizon) (geometricParameters steps 0 horizon)
        (∃ outer inner, good outer inner) ∧
        ∀ outer inner, good outer inner →
          RowConclusions a (discreteSymbol steps) μ horizon outer inner := by
  exact InhomogeneousModels.theorem214Discrete

/-- Theorem 2.14, real-time pure-birth process. -/
theorem theorem214Continuous :
  ∀ a : Rates, ∃ μ : Measure (ℝ≥0 → InfiniteArray),
    PackedArrayPathLaw (fun N => arrayContinuous N a) μ ∧
    (∃ outer inner, CorrelationContours a outer inner ∅ ∅) ∧
    ∀ (horizon : ℝ≥0) (outer inner : Contour),
      CorrelationContours a outer inner ∅ ∅ →
      RowConclusions a continuousSymbol μ horizon outer inner := by
  exact InhomogeneousModels.theorem214Continuous

/-- Theorem 2.20, finite-set inclusions and all ordered top prefixes. -/
theorem theorem220 :
  ∀ (a : Rates) (ζ ā : ℝ) (hζ : 0 < ζ) (hmean : Tendsto (rateMean a) atTop (𝓝 ā)),
    let μ := besselLaw (ζ * ā) (mul_pos hζ (rateMean_limit_pos a hmean)).le
    (∀ S : Finset ℤ, (((μ : Measure Config) (inclusion S)).toReal : ℂ) =
      Matrix.det (fun i j : S => discreteBesselKernel (ζ * ā) i.val j.val)) ∧
    Tendsto (prelimitProbability a ζ hζ.le) atTop (𝓝 μ) ∧
    (∀ᵐ η ∂(μ : Measure Config), StrictAnti (orderedPoint η) ∧
      Set.range (orderedPoint η) = {x : ℤ | η x = true}) ∧
    ∀ m : ℕ, TendstoInDistribution (fun n => actualTop ζ hζ.le m n) atTop
      (fun η (i : Fin (m + 1)) => orderedPoint η i.val)
      (fun _ : ℕ => packedContinuousPathMeasure a) (μ : Measure Config) := by
  exact InhomogeneousModels.theorem220

/-- Theorem 2.20, uniqueness from finite-set inclusion determinants. -/
theorem discreteBesselLaw_unique (σ : ℝ) (hσ : 0 < σ) (ν : ProbabilityMeasure Config)
    (hν : ∀ S : Finset ℤ, (((ν : Measure Config) (inclusion S)).toReal : ℂ) =
      Matrix.det (fun i j : S => discreteBesselKernel σ i.val j.val)) :
    ν = besselLaw σ hσ.le := by
  exact InhomogeneousModels.discreteBesselLaw_unique σ hσ ν hν

/-- Remark 2.21 restricted to concentric circles. -/
theorem besselNestedCircles :
  ∀ (σ : ℝ) (x y : ℤ) {inner outer : ℝ} (hi : 0 < inner) (hio : inner < outer),
    discreteBesselKernel σ x y = doubleContourIntegral
      (circleContour 0 inner hi) (circleContour 0 outer (hi.trans hio)) (fun zv =>
        zv.1 ^ x / zv.2 ^ (y + 1) *
          Complex.exp (zv.1⁻¹ - zv.2⁻¹ + (zv.2 - zv.1) * (σ : ℂ)) / (zv.2 - zv.1)) := by
  exact InhomogeneousModels.discreteBesselKernel_nestedCircle

/-- Theorem 2.24, Bernoulli and geometric, repeated tilts and the source contour range. -/
theorem theorem224Discrete :
  ∀ (kind : LevelTiltKind) (a : Rates) (γ : ℕ → ℝ) (hγ : ∀ k, kind.admissible (γ k)),
    kind.spatialAdmissible a → ∀ step, kind.discreteStep = some step →
    ∃ μ : Measure (ℕ → InfiniteArray),
      PackedArrayPathLaw (fun _ => LevelDiscreteArrayPath.transition (tiltedLevelRates kind a γ hγ) step) μ ∧
      (∃ R C, a.spread < R ∧ RateContour a R C ∧ (kind = .geometric → R ≤ 1)) ∧
      ∀ R C, 0 < R → RateContour a R C → (kind = .geometric → R ≤ 1) →
        LevelRowConclusions kind a γ (fun s t => kind.natTime (t - s)) C μ := by
  intro kind a γ hγ ha step hstep
  obtain ⟨μ, hμ, hcontours, hrow⟩ := InhomogeneousModels.theorem224Discrete kind a γ hγ ha step hstep
  refine ⟨μ, hμ, hcontours, fun R C _ hC hgeom => ?_⟩
  obtain ⟨R₀, _, hR₀, _, hgeom₀⟩ := hcontours
  exact hrow (max R₀ R) C (hR₀.trans_le (le_max_left _ _))
    (hC.mono (le_max_right _ _)) (fun h => max_le (hgeom₀ h) (hgeom h))

/-- Theorem 2.24, independently bounded birth rates at each level. -/
theorem theorem224Continuous :
  ∀ (a : Rates) (γ : ℕ → ℝ) (hγ : ∀ k, 0 ≤ γ k),
    ∃ μ : Measure (ℝ≥0 → InfiniteArray),
      PackedArrayPathLaw (fun (_ : ℕ) (s t : ℝ≥0) =>
        LevelBirthArray.birth (tiltedLevelRates .pureBirth a γ hγ) (t - s : ℝ≥0)) μ ∧
      (∃ R C, 0 < R ∧ RateContour a R C) ∧
      ∀ R C, 0 < R → RateContour a R C →
        LevelRowConclusions .pureBirth a γ (fun s t => t - s) C μ := by
  exact InhomogeneousModels.theorem224Continuous

/-- Theorem 2.24 and Remark 2.25, symmetry of finite history weights. -/
theorem levelFiniteHistoryWeight_permute {τ : Type*} [Zero τ]
    (kind : LevelTiltKind) (a : Rates) (C : Contour) (lag : τ → τ → kind.Time)
    {n m : ℕ} (γ : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (times : Fin (m + 1) → τ) (states : Fin (m + 1) → W n) :
    finiteHistoryWeight (fun s t => levelRowKernel a C kind (lag s t) (γ ∘ σ))
        (packedRow n) times states =
      finiteHistoryWeight (fun s t => levelRowKernel a C kind (lag s t) γ)
        (packedRow n) times states := by
  exact InhomogeneousModels.levelFiniteHistoryWeight_permute kind a C lag γ σ times states

/-- Theorem 2.28, independent discrete walks and actual infinite survival. -/
theorem theorem228Discrete :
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
            levelRowKernel a C kind.levelKind (kind.time d) γ y z := by
  exact InhomogeneousModels.theorem228Discrete

/-- Theorem 2.28, independent continuous walks and all-time survival. -/
theorem theorem228Continuous :
  ∀ (n : ℕ) (a : Rates) (γ : Fin (n+1) → ℝ)
      (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i)),
    ConditionedSurvival.DriftSeparation a .pureBirth γ →
    let b := tiltedFamily a γ hγ
    (∃ C : Contour, ∀ k, (a.atSite k : ℂ) ∈ C.inside) ∧
    (∀ x : W (n+1),
      (actualMeasure b x).map (fun ω (i : Fin (n+1)) (t : ℝ≥0) =>
        DetStructures.Path.timeState (α := Fin (n+1) → ℕ) t ω i) =
        Measure.pi (fun i => ConditionedBirthSeparation.scalarPathLaw (b i) (x.val i)) ∧
      0 < (actualMeasure b x).real (ForeverEvent (n+1)) ∧
      IsProbabilityMeasure (foreverConditionedMeasure b x)) ∧
    ∀ (C : Contour), (∀ k, (a.atSite k : ℂ) ∈ C.inside) →
      (∀ (t : ℝ≥0) (x y : W (n+1)),
        ((foreverConditionedMeasure b x).real
            {ω | DetStructures.Path.timeState t ω = y.val} : ℂ) =
          levelRowKernel a C .pureBirth t γ x y) ∧
      ∀ (m : ℕ) (x : W (n+1)) (times : Fin (m+1) → ℝ≥0), Monotone times → ∀
        (states : Fin (m+1) → W (n+1)) (t : ℝ≥0),
        times (Fin.last m) ≤ t → ∀ y : W (n+1),
        ((foreverConditionedMeasure b x).real (ObservationEvent times states ∩
            {ω | DetStructures.Path.timeState t ω = y.val}) : ℂ) =
          ((foreverConditionedMeasure b x).real (ObservationEvent times states) : ℂ) *
            levelRowKernel a C .pureBirth (t - times (Fin.last m)) γ (states (Fin.last m)) y := by
  exact InhomogeneousModels.theorem228Continuous

/-- Theorem 2.32, stated precisely as Theorem 9.6. -/
theorem theorem232 :
  (∀ (a : Rates) (steps : ℕ → DiscreteStep), (∀ k, (steps k).admissible a) →
    ∀ (s t : ℕ), s ≤ t →
      (∃ C, ScalarIntervalContour a C (geometricParameters steps s t)) ∧
      ∀ C, ScalarIntervalContour a C (geometricParameters steps s t) →
        SignedEdges a C (discreteSymbol steps s t) ∧
        EdgeTransitions a C (discreteSymbol steps s t) (fun _ => arrayDiscrete a steps s t)) ∧
  ∀ (a : Rates) (s t : ℝ≥0), s ≤ t →
    (∃ C, ScalarIntervalContour a C ∅) ∧
    ∀ C, ScalarIntervalContour a C ∅ →
      SignedEdges a C (continuousSymbol s t) ∧
      EdgeTransitions a C (continuousSymbol s t) (fun N => arrayContinuous N a s t) := by
  exact InhomogeneousModels.theorem232

/-- Theorem 2.37, probability coherence and extremality with corrected normalization. -/
theorem theorem237 :
  ∀ (a : Rates), 1 ≤ a.lower → ∀ (ω : GraphParameters a),
    (∃ (R : ℝ) (C : Contour), 0 < R ∧ ω.beta 0 * R < 1 ∧ RateContour a R C) ∧
    ∀ (R : ℝ) (C : Contour), 0 < R → ω.beta 0 * R < 1 → RateContour a R C →
      GraphDuality.correctedMass a C ω.symbol ∈ (GraphDuality.coherentSet a).extremePoints ℝ := by
  exact InhomogeneousModels.theorem237

/-- Proposition 2.40, involution of the height function on stable arrays. -/
theorem proposition240 :
  Function.Involutive HeightDuality.height := by
  exact HeightDuality.height_involutive

/-- Proposition 2.43, simultaneous stability at all times. -/
theorem proposition243Birth (θ : ℕ → ℕ → ℝ) (h : ContinuousEnvironment θ)
    (x : StableArray) :
    ∀ᵐ ω ∂HeightDualityBirthPath.depthMeasure (environmentRates θ h) x.val,
      ∀ t : ℝ≥0, Stable (HeightDualityBirthPath.realization ω t) := by
  exact HeightDuality.proposition243Birth θ h x

/-- Proposition 2.43, simultaneous stability at all times. -/
theorem proposition243Bernoulli (θ : ℕ → ℕ → ℝ) (h : DiscreteEnvironment θ)
    (x : StableArray) :
    ∀ᵐ ω ∂HeightDualityDiscretePath.pathMeasure (environmentRates θ h.continuous)
      (.bernoulli 1) (bernoulliEnvironment_admissible θ h) x.val, ∀ t : ℕ, Stable (ω t) := by
  exact HeightDuality.proposition243Bernoulli θ h x

/-- Proposition 2.43, simultaneous stability at all times. -/
theorem proposition243Geometric (θ : ℕ → ℕ → ℝ) (h : DiscreteEnvironment θ)
    (x : StableArray) :
    ∀ᵐ ω ∂HeightDualityDiscretePath.pathMeasure (geometricEnvironmentRates θ h)
        (.geometric 1) zero_le_one x.val, ∀ t : ℕ, Stable (ω t) := by
  exact HeightDuality.proposition243Geometric θ h x

/-- Theorem 2.44, height transposition of the actual path measures. -/
theorem theorem244 :
  (∀ θ h x, (HeightDualityBirthPath.pathMeasure (HeightDuality.environmentRates θ h) x.val).map
    HeightDuality.heightPath = HeightDualityBirthPath.pathMeasure
      (HeightDuality.environmentRates (fun u n => θ n u) h.transpose) (HeightDuality.height x).val) ∧
  (∀ θ h x, (HeightDualityDiscretePath.pathMeasure (HeightDuality.environmentRates θ h.continuous)
    (.bernoulli 1) (HeightDuality.bernoulliEnvironment_admissible θ h) x.val).map HeightDuality.heightPath =
      HeightDualityDiscretePath.pathMeasure (HeightDuality.geometricEnvironmentRates (fun u n => θ n u) h.transpose)
        (.geometric 1) zero_le_one (HeightDuality.height x).val) ∧
  (∀ θ h x, (HeightDualityDiscretePath.pathMeasure (HeightDuality.geometricEnvironmentRates θ h)
    (.geometric 1) zero_le_one x.val).map HeightDuality.heightPath = HeightDualityDiscretePath.pathMeasure
      (HeightDuality.environmentRates (fun u n => θ n u) h.transpose.continuous) (.bernoulli 1)
      (HeightDuality.bernoulliEnvironment_admissible _ h.transpose) (HeightDuality.height x).val) := by
  exact InhomogeneousModels.theorem244

/-- Theorem 2.48, a single probability coupling of every size. -/
theorem theorem248 :
  ∀ (a : Rates), a.upper < 1 → ∀ (z₁ z₂ : ℕ → ℝ),
    (∀ x, 0 < z₁ x) → (∀ x, 0 < z₂ x) →
    (∀ x, z₁ x / (z₁ x + z₂ x) = a.atSite x) →
    ∃ μ : Measure CoverTrajectory, IsProbabilityMeasure μ ∧
      (∀ (k : ℕ) (d : DimerCover k),
        μ.real {trajectory | trajectory k = d} = normalizedMass (separableWeight z₁ z₂ k) d) ∧
      (∀ n : ℕ, ∀ᵐ d ∂μ, coverRowPath n d 0 = packedRow (n+1)) ∧
      ∀ h : ℕ, (∃ C I, rowContours a h C I) ∧
        ∀ C I, rowContours a h C I → ∀ n, CoverRowConclusions a μ h C I n := by
  exact InhomogeneousModels.theorem248

/-- Theorem 2.50, conditioned scalar bridges and weak bottom-path limits. -/
theorem theorem250 :
  ∀ (a : Rates) (c : ℝ) (A B m : ℕ) (α : Fin A → ℝ) (β : Fin B → ℝ)
    (H : Finset (Fin A)) (order : Fin (m+2) ≃ Fin A ⊕ Fin B),
    0 ≤ c → c < 1/3 → CoreBounds a c →
    PolynomialBounds c α β (Fin.elim0 : Fin 0 → ℝ) H →
    ∃ (η : ℝ) (ν : (N : ℕ) → ProbabilityMeasure (RawHistory (1*N) m))
      (μ : ProbabilityMeasure (Occupation m)),
      0 < η ∧ η < 1-2*c ∧
      (∀ N, (ν N : Measure (RawHistory (1*N) m)) =
        ProbabilityTheory.cond (independentHistoryLaw a (sourceSteps α β order) (1*N) m)
          (bridgeEvent (sourceSteps α β order) (1*N) H.card m)) ∧
      (∀ᵐ ω ∂(μ : Measure (Occupation m)), ∀ r : Fin (m+1),
        StrictMono (fun i : ℕ => readRank H.card r i ω) ∧
        (∀ i, readRank H.card r i ω ∈ Set.Icc i (H.card+i)) ∧
        ∀ x, ω (r,x) = true ↔ ∃ i, readRank H.card r i ω = x) ∧
      (∀ (ρ σ : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ), η < ρ → ρ < 1 → 1 < σ → σ < η⁻¹ →
        ∀ (k : ℕ) (sites : Fin (k+1) → Sites m), Function.Injective sites →
          (((μ : Measure (Occupation m))
            {ω | ∀ i, ∃ j, readRank H.card (sites i).1 j ω = (sites i).2}).toReal : ℂ) =
            Matrix.det (fun i j => bridgeSourceLimitKernel a α β H order ρ σ hρ hσ (sites i) (sites j))) ∧
      ∀ k : ℕ, Tendsto (fun N => (ν N).map (rawFiniteBottomPaths k)) atTop
        (𝓝 (μ.map (bottomPaths H.card k))) := by
  exact InhomogeneousModels.theorem250

/-- Theorem 9.5, explicit stochastic edge transitions for all starts. -/
theorem theorem95 :
  (∀ (a : Rates) (steps : ℕ → DiscreteStep), (∀ k, (steps k).admissible a) →
    ∀ (s t : ℕ), s ≤ t →
      (∃ C, ScalarIntervalContour a C (geometricParameters steps s t)) ∧
      ∀ C, ScalarIntervalContour a C (geometricParameters steps s t) →
        EdgeTransitions a C (discreteSymbol steps s t) (fun _ => arrayDiscrete a steps s t)) ∧
  ∀ (a : Rates) (s t : ℝ≥0), s ≤ t →
    (∃ C, ScalarIntervalContour a C ∅) ∧
    ∀ C, ScalarIntervalContour a C ∅ →
      EdgeTransitions a C (continuousSymbol s t) (fun N => arrayContinuous N a s t) := by
  exact InhomogeneousModels.theorem95

/-- Theorem 9.6, signed determinantal extensions of the edge laws. -/
theorem theorem96 :
  (∀ (a : Rates) (steps : ℕ → DiscreteStep), (∀ k, (steps k).admissible a) →
    ∀ (s t : ℕ), s ≤ t →
      (∃ C, ScalarIntervalContour a C (geometricParameters steps s t)) ∧
      ∀ C, ScalarIntervalContour a C (geometricParameters steps s t) →
        SignedEdges a C (discreteSymbol steps s t) ∧
        EdgeTransitions a C (discreteSymbol steps s t) (fun _ => arrayDiscrete a steps s t)) ∧
  ∀ (a : Rates) (s t : ℝ≥0), s ≤ t →
    (∃ C, ScalarIntervalContour a C ∅) ∧
    ∀ C, ScalarIntervalContour a C ∅ →
      SignedEdges a C (continuousSymbol s t) ∧
      EdgeTransitions a C (continuousSymbol s t) (fun N => arrayContinuous N a s t) := by
  exact InhomogeneousModels.theorem96

/-- Theorem 12.5 at the final size. -/
theorem theorem125 {N : ℕ} {W : Weighting N} (hW : Positive W) (d : DimerCover N) :
    shuffleDistribution W d = normalizedMass W d := by
  exact AztecShuffle.theorem125 hW d

/-- Theorem 12.5 at every intermediate size for the prescribed renewal weights. -/
theorem theorem125_at_stage (k m : ℕ) {W : Weighting (k+m)} (hW : Positive W)
    (d : DimerCover k) :
    shuffleDistribution (renewMany k m W) d = normalizedMass (renewMany k m W) d := by
  exact AztecShuffle.theorem125_at_stage k m hW d

end ComparatorChecks
