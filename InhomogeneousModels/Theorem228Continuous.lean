module

public import InhomogeneousModels.ConditionedBirthConclusion
public import InhomogeneousModels.ConditionedBirthForeverFDD
public import InhomogeneousModels.ConditionedBirthSeparationPathLaws

/-! The continuous branch of Theorem 2.28 on the actual independent
particle trajectories, conditioned on no collision at every real time. -/
@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal BigOperators
noncomputable section

namespace InhomogeneousModels

open ConditionedBirth

/-- The pure-birth conclusion, with Markov factorization at the end of
every ordered finite observation history. Delays of length zero are
included. The source row has positive size. -/
def Theorem228Continuous : Prop :=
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
            levelRowKernel a C .pureBirth (t - times (Fin.last m)) γ (states (Fin.last m)) y

theorem theorem228Continuous : Theorem228Continuous := by
  intro n a γ hγ hgap
  dsimp only
  let b := tiltedFamily a γ hγ
  let h (x : W (n+1)) := (actualMeasure b x).real (ForeverEvent (n+1))
  have hpos := conditionedBirth_survivalProbability_pos a γ hγ hgap
  refine ⟨?_, fun x => ⟨?_, hpos x, foreverConditionedMeasure_probability b x (hpos x)⟩, ?_⟩
  · obtain ⟨C,_,hC,_⟩ := exists_newtonContour_at_zero a 1 zero_lt_one
    exact ⟨C,hC.2⟩
  · exact ConditionedBirthSeparation.scan_path_law_eq_product b x.val
  · intro C hC
    refine ⟨conditionedBirth_endpoint_eq_levelRowKernel a γ hγ hgap C hC, ?_⟩
    intro m x times ht states t hlt y
    let s := times (Fin.last m)
    let z := states (Fin.last m)
    have hh := foreverConditionedMeasure_history_next b h (fun _ => rfl)
      x times ht states t hlt y (hpos z).ne'
    have he : ((killedMass b ((t : ℝ) - s) z y * (h y / h z)) : ℝ) =
        (killedMass b (t - s : ℝ≥0) z y * (h y / h z)) := by
      rw [NNReal.coe_sub hlt]
    have hk := conditionedBirth_transform_eq_levelRowKernel a γ hγ hgap C hC (t - s) z y
    calc
      _ = ((((foreverConditionedMeasure b x).real (ObservationEvent times states) *
             (killedMass b ((t : ℝ) - s) z y * (h y / h z))) : ℝ) : ℂ) := congrArg Complex.ofReal hh
      _ = _ := by rw [he, Complex.ofReal_mul, hk]

/-- Full ordered cylinder formula in terms of the source kernel (15). -/
theorem conditionedBirth_fdd_eq_levelRowKernel (a : Rates) {n m : ℕ}
    (γ : Fin (n+1) → ℝ) (hγ : ∀ i, LevelTiltKind.pureBirth.admissible (γ i))
    (hgap : ConditionedSurvival.DriftSeparation a .pureBirth γ)
    (C : Contour) (hC : ∀ k, (a.atSite k : ℂ) ∈ C.inside) (x : W (n+1))
    (times : Fin (m+1) → ℝ≥0) (ht : Monotone times) (states : Fin (m+1) → W (n+1)) :
    ((foreverConditionedMeasure (tiltedFamily a γ hγ) x).real
      (ObservationEvent times states) : ℂ) =
      finiteHistoryWeight (fun s t => levelRowKernel a C .pureBirth (t - s) γ) x times states := by
  let b := tiltedFamily a γ hγ
  let h (x : W (n+1)) := (actualMeasure b x).real (ForeverEvent (n+1))
  have hpos := conditionedBirth_survivalProbability_pos a γ hγ hgap
  rw [foreverConditionedMeasure_fdd_doob b h (fun _ => rfl) hpos x times ht states,
    DetStructures.Path.fdd_delta, finiteHistoryWeight]
  push_cast
  have hk (t : ℝ≥0) (u v : W (n+1)) :
      (survivalDoobKernel b h t u v : ℂ) = levelRowKernel a C .pureBirth t γ u v :=
    conditionedBirth_transform_eq_levelRowKernel a γ hγ hgap C hC t u v
  simp only [hk, tsub_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← NNReal.coe_sub (ht i.castSucc_le_succ), hk]

end InhomogeneousModels
