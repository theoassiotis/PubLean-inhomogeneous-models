module

public import InhomogeneousModels.AztecParticlePathLaw

/-! One actual mark-space coupling supplies all graph sizes and all
depths of the packed Bernoulli array path, simultaneously. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators

namespace InhomogeneousModels.AztecParticle
open AztecGeometry

def markedInfinitePath (ω : MarkField) (t : ℕ) : InfiniteArray :=
  shearedInfiniteArray (markedCovers ω) (markedCovers_related ω) t

theorem markedInfinitePath_truncate (ω : MarkField) (t N : ℕ) :
    (markedInfinitePath ω t).truncate N = markedArray ω t N := rfl

theorem measurable_arrayTruncate (N : ℕ) : Measurable (fun z : InfiniteArray => z.truncate N) :=
  measurable_iff_comap_le.mpr (le_iSup (fun M : ℕ =>
    MeasurableSpace.comap (fun z : InfiniteArray => z.truncate M) ⊤) N)

@[fun_prop] theorem measurable_markedInfinitePath : Measurable markedInfinitePath := by
  apply Measurable.of_eval
  intro t
  apply measurable_iff_comap_le.mpr
  change (⨆ N : ℕ, MeasurableSpace.comap (fun z : InfiniteArray => z.truncate N) ⊤).comap
    (fun ω => markedInfinitePath ω t) ≤ _
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro N
  rw [MeasurableSpace.comap_comp]
  exact (measurable_markedArray t N).comap_le

def markedInfinitePathLaw (a : Rates) : Measure (ℕ → InfiniteArray) :=
  (markFieldLaw a.atSite).map markedInfinitePath

theorem markedInfinitePathLaw_probability (a : Rates) (ha : ∀ x, a.atSite x < 1) :
    IsProbabilityMeasure (markedInfinitePathLaw a) := by
  let := markFieldLaw_probability a.atSite (fun x => ⟨a.atSite_pos x,ha x⟩)
  unfold markedInfinitePathLaw
  infer_instance

theorem measurable_truncatePath (N : ℕ) :
    Measurable (fun (z : ℕ → InfiniteArray) t => (z t).truncate N) :=
  Measurable.of_eval (fun t => (measurable_arrayTruncate N).comp (measurable_pi_apply t))

theorem markedInfinitePathLaw_truncate (a : Rates) (N : ℕ) :
    (markedInfinitePathLaw a).map (fun z t => (z t).truncate N) = markedArrayPathLaw a N := by
  rw [markedInfinitePathLaw,Measure.map_map (measurable_truncatePath N) measurable_markedInfinitePath]
  rfl

                                                                       
                                             
theorem markedInfinitePathLaw_packed (a : Rates) (hB : BernoulliBound a 1)
    (ha : ∀ x, a.atSite x < 1) :
    PackedArrayPathLaw (fun _ => arrayDiscrete a (fun _ => .bernoulli 1)) (markedInfinitePathLaw a) := by
  refine ⟨markedInfinitePathLaw_probability a ha,?_⟩
  intro N m times states htimes _
  have he : markedInfinitePathLaw a {z | ∀ i, (z (times i)).truncate N = states i} =
      markedArrayPathLaw a N {z | ∀ i, z (times i) = states i} := by
    rw [← markedInfinitePathLaw_truncate]
    rw [Measure.map_apply (measurable_truncatePath N) (by measurability)]
    rfl
  rw [he,markedArrayPathLaw_eq_receiving a hB ha]
  exact DiscreteArrayProcess.finitePathMeasure_fdd a (fun _ => .bernoulli 1)
    (unitBernoulli_admissible a hB) N m times states htimes.monotone

def coverRowPath (n : ℕ) (d : CoverTrajectory) (t : ℕ) : W (n+1) :=
  particleRow (d (t+n+1)) ⟨n,by omega⟩

@[fun_prop] theorem measurable_coverRowPath (n : ℕ) : Measurable (coverRowPath n) := by
  apply Measurable.of_eval
  intro t
  exact (measurable_of_countable (fun d : DimerCover (t+n+1) =>
    particleRow d ⟨n,by omega⟩)).comp (measurable_pi_apply _)

theorem topRow_markedArray (ω : MarkField) (t n : ℕ) :
    topRow (markedArray ω t (n+1)) = coverRowPath n (markedCovers ω) t := by
  apply Subtype.ext
  rfl

                                                                     
                                                               
theorem coverRowPath_law (a : Rates) (hB : BernoulliBound a 1)
    (ha : ∀ x, a.atSite x < 1) (n : ℕ) :
    (markFieldLaw a.atSite).map (fun ω => coverRowPath n (markedCovers ω)) =
      (DiscreteArrayProcess.finitePathMeasure a (fun _ => .bernoulli 1)
        (unitBernoulli_admissible a hB) (n+1)).map (fun z t => topRow (z t)) := by
  have h := congrArg (fun ν : Measure (ℕ → Array (n+1)) => ν.map (fun z t => topRow (z t)))
    (markedArrayPathLaw_eq_receiving a hB ha (n+1))
  rw [markedArrayPathLaw,Measure.map_map (by fun_prop) (by fun_prop)] at h
  simpa only [Function.comp_def,topRow_markedArray] using h

end InhomogeneousModels.AztecParticle
