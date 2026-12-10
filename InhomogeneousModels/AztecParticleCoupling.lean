module

public import InhomogeneousModels.AztecParticleInfiniteLaw
public import InhomogeneousModels.AztecShuffleMarkMarginals
public import InhomogeneousModels.HeightDualityPathMeasureExt

                                                                    
                                                                            
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators

namespace InhomogeneousModels.AztecParticle
open AztecGeometry

theorem receivingInfinitePath_truncate (a : Rates) (hB : BernoulliBound a 1) (N : ℕ) :
    (DiscreteArrayProcess.packedDiscretePathMeasure a (fun _ => .bernoulli 1)
      (unitBernoulli_admissible a hB)).map (fun z t => (z t).truncate N) =
      DiscreteArrayProcess.finitePathMeasure a (fun _ => .bernoulli 1)
        (unitBernoulli_admissible a hB) N := by
  rw [DiscreteArrayProcess.packedDiscretePathMeasure,Measure.map_map
    (measurable_truncatePath N) DiscreteArrayProcess.measurable_depthPathToArray]
  have he : (fun x : DiscreteArrayProcess.TraceDepthTrajectory =>
      fun t => (DiscreteArrayProcess.depthPathToArray x t).truncate N) =ᵐ[
        DiscreteArrayProcess.discreteDepthMeasure a (fun _ => .bernoulli 1)
          (unitBernoulli_admissible a hB)] (fun x => x N) := by
    filter_upwards [DiscreteArrayProcess.discreteDepthMeasure_coherent a
      (fun _ => .bernoulli 1) (unitBernoulli_admissible a hB)] with x hx
    funext t
    exact DiscreteArrayProcess.truncate_depthPathToArray hx t N
  simp only [Function.comp_def]
  rw [Measure.map_congr he,DiscreteArrayProcess.discreteDepthMeasure_marginal]

                                                                    
                                                                         
theorem markedInfinitePathLaw_eq_receiving (a : Rates) (hB : BernoulliBound a 1)
    (ha : ∀ x, a.atSite x < 1) :
    markedInfinitePathLaw a =
      DiscreteArrayProcess.packedDiscretePathMeasure a (fun _ => .bernoulli 1)
        (unitBernoulli_admissible a hB) := by
  let := markedInfinitePathLaw_probability a ha
  apply HeightDuality.arrayPathMeasure_eq_of_depth_cylinders
  intro N m times states _
  have hm : MeasurableSet {z : ℕ → Array N | ∀ i, z (times i) = states i} := by measurability
  have he (μ : Measure (ℕ → InfiniteArray)) :
      μ {z | ∀ i, (z (times i)).truncate N = states i} =
        (μ.map (fun z t => (z t).truncate N)) {z | ∀ i, z (times i) = states i} := by
    rw [Measure.map_apply (measurable_truncatePath N) hm]
    rfl
  rw [he,he,markedInfinitePathLaw_truncate,receivingInfinitePath_truncate a hB N,
    markedArrayPathLaw_eq_receiving a hB ha N]

/-- The source's observed row path is read directly from the single
actual infinite cover coupling, with shift t+n+1 for row size n+1. -/
theorem markedCoverLaw_row_path (a : Rates) (hB : BernoulliBound a 1)
    (ha : ∀ x, a.atSite x < 1) (n : ℕ) :
    (AztecShuffle.markedCoverLaw a.atSite).map (coverRowPath n) =
      (DiscreteArrayProcess.finitePathMeasure a (fun _ => .bernoulli 1)
        (unitBernoulli_admissible a hB) (n+1)).map (fun z t => topRow (z t)) := by
  rw [AztecShuffle.markedCoverLaw,Measure.map_map (measurable_coverRowPath n) (by fun_prop)]
  exact coverRowPath_law a hB ha n

theorem unitBernoulliBound_of_upper_lt_one (a : Rates) (hu : a.upper < 1) :
    BernoulliBound a 1 := by
  have hp : 0 < a.upper := (a.atSite_pos 0).trans_le (a.le_upper 0)
  exact ⟨zero_le_one,(one_le_inv₀ hp).mpr hu.le⟩

/-- The normalized representative of Theorem2.48 has one explicit
coupling of every finite weighted dimer law and every observed row path. -/
theorem normalized_coupling (a : Rates) (hu : a.upper < 1) :
    ∃ μ : Measure CoverTrajectory, IsProbabilityMeasure μ ∧
      (∀ (k : ℕ) (d : DimerCover k),
        μ.real {trajectory | trajectory k = d} = normalizedMass (normalizedWeight a.atSite k) d) ∧
      ∀ n : ℕ, μ.map (coverRowPath n) =
        (DiscreteArrayProcess.finitePathMeasure a (fun _ => .bernoulli 1)
          (unitBernoulli_admissible a (unitBernoulliBound_of_upper_lt_one a hu)) (n+1)).map
            (fun z t => topRow (z t)) := by
  have ha : ∀ x, a.atSite x < 1 := fun x => (a.le_upper x).trans_lt hu
  refine ⟨AztecShuffle.markedCoverLaw a.atSite,
    AztecShuffle.markedCoverLaw_probability a.atSite (fun x => ⟨a.atSite_pos x,ha x⟩),?_,?_⟩
  · exact AztecShuffle.markedCoverLaw_marginal a.atSite (fun x => ⟨a.atSite_pos x,ha x⟩)
  · exact markedCoverLaw_row_path a (unitBernoulliBound_of_upper_lt_one a hu) ha

/-- Ratio(26) representatives share this same actual coupling. -/
theorem separable_coupling (a : Rates) (hu : a.upper < 1) (z₁ z₂ : ℕ → ℝ)
    (h₁ : ∀ x, 0 < z₁ x) (h₂ : ∀ x, 0 < z₂ x)
    (hratio : ∀ x, z₁ x/(z₁ x+z₂ x) = a.atSite x) :
    ∃ μ : Measure CoverTrajectory, IsProbabilityMeasure μ ∧
      (∀ (k : ℕ) (d : DimerCover k),
        μ.real {trajectory | trajectory k = d} = normalizedMass (separableWeight z₁ z₂ k) d) ∧
      ∀ n : ℕ, μ.map (coverRowPath n) =
        (DiscreteArrayProcess.finitePathMeasure a (fun _ => .bernoulli 1)
          (unitBernoulli_admissible a (unitBernoulliBound_of_upper_lt_one a hu)) (n+1)).map
            (fun z t => topRow (z t)) := by
  have ha : ∀ x, 0 < a.atSite x ∧ a.atSite x < 1 :=
    fun x => ⟨a.atSite_pos x,(a.le_upper x).trans_lt hu⟩
  refine ⟨AztecShuffle.markedCoverLaw a.atSite,AztecShuffle.markedCoverLaw_probability a.atSite ha,?_,?_⟩
  · exact AztecShuffle.markedCoverLaw_marginal_separable a.atSite z₁ z₂ ha h₁ h₂ hratio
  · exact markedCoverLaw_row_path a (unitBernoulliBound_of_upper_lt_one a hu) (fun x => (ha x).2)

end InhomogeneousModels.AztecParticle
