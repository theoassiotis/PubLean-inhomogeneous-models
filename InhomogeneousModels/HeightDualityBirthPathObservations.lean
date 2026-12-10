module

public import InhomogeneousModels.HeightDualityBirthPathConsequences
public import DetStructures.ArrayPath.Consequences

/-! Whole finite-depth clock laws of the arbitrary-start infinite process.
This adapter permits path events to be checked using the literal birth clock
and skeleton, rather than an abstract finite-dimensional law assumption. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
namespace InhomogeneousModels.HeightDualityBirthPath
open DetStructures.ArrayPath

/-- Every finite set of real-time finite-depth observations has exactly the
law of the actual clock-and-skeleton process, including negative-time extension. -/
theorem processMeasure_finiteSample_observations (b : ℕ → Rates) (x : InfiniteArray)
    (N : ℕ) (I : Finset ℝ) :
    (processMeasure b x).map (fun (ω : Space) (j : I) => DetStructures.restrict N (eval j.val ω)) =
      (sampleMeasure b x N).map
        (fun (ω : DetStructures.Path.Sample (DetStructures.State N)) (j : I) => DetStructures.Path.timeState j.val ω) := by
  by_cases hI : I.Nonempty
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hI)
    let e : Fin (n+1) ≃o I := I.orderIsoOfFin hn
    let times : Fin (n+1) → ℝ≥0 := fun j => ⟨max (e j).val 0, le_max_right _ _⟩
    have hmono : Monotone times := fun i j hij => max_le_max (e.monotone hij) le_rfl
    let obsP : Space → (Fin (n+1) → DetStructures.State N) :=
      fun ω j => DetStructures.restrict N (eval (times j) ω)
    let obsS : DetStructures.Path.Sample (DetStructures.State N) → (Fin (n+1) → DetStructures.State N) :=
      fun ω j => DetStructures.Path.timeState (times j) ω
    have hP : Measurable obsP :=
      Measurable.of_eval fun j => measurable_finite_eval N (times j)
    have hS : Measurable obsS :=
      Measurable.of_eval fun j => DetStructures.Path.measurable_timeState (times j)
    have hm : (processMeasure b x).map obsP = (sampleMeasure b x N).map obsS := by
      apply Measure.ext_of_singleton
      intro a
      rw [Measure.map_apply hP (measurableSet_singleton a),
        Measure.map_apply hS (measurableSet_singleton a)]
      exact (processMeasure_fdd b x N n times hmono a).trans
        (sampleMeasure_fdd b x N times hmono a).symm
    let inv : (Fin (n+1) → DetStructures.State N) → (I → DetStructures.State N) := fun a q => a (e.symm q)
    have hinv : Measurable inv := Measurable.of_eval fun q => measurable_pi_apply _
    have hiP : inv ∘ obsP = (fun (ω : Space) (j : I) => DetStructures.restrict N (eval j.val ω)) := by
      funext ω j
      change DetStructures.restrict N (eval (max (e (e.symm j)).val 0) ω) = DetStructures.restrict N (eval j.val ω)
      simp only [OrderIso.apply_symm_apply, eval_max_zero]
    have hiS : inv ∘ obsS =
        (fun (ω : DetStructures.Path.Sample (DetStructures.State N)) (j : I) => DetStructures.Path.timeState j.val ω) := by
      funext ω j
      change DetStructures.Path.timeState (max (e (e.symm j)).val 0) ω = DetStructures.Path.timeState j.val ω
      simp only [OrderIso.apply_symm_apply, timeState_max_zero]
    rw [← hiP, ← hiS, ← Measure.map_map hinv hP, ← Measure.map_map hinv hS, hm]
  · have : IsEmpty I := ⟨fun q => hI ⟨q.val, q.property⟩⟩
    apply Measure.ext_of_singleton
    intro a
    have he : ({a} : Set (I → DetStructures.State N)) = Set.univ := Set.eq_univ_of_forall fun b =>
      Set.mem_singleton_iff.mpr (Subsingleton.elim b a)
    simp [he]

/-- Each entire finite-depth real path has the actual clock-and-skeleton law,
on the product evaluation sigma algebra. No path-law assumption beyond the
explicit finite-dimensional `ProcessLaw` remains. -/
theorem processMeasure_finitePathLaw (b : ℕ → Rates) (x : InfiniteArray) (N : ℕ) :
    (processMeasure b x).map (fun (ω : Space) (t : ℝ) => DetStructures.restrict N (eval t ω)) =
      (sampleMeasure b x N).map
        (fun (ω : DetStructures.Path.Sample (DetStructures.State N)) (t : ℝ) => DetStructures.Path.timeState t ω) := by
  let obsP : Space → (ℝ → DetStructures.State N) := fun ω t => DetStructures.restrict N (eval t ω)
  let obsS : DetStructures.Path.Sample (DetStructures.State N) → (ℝ → DetStructures.State N) := fun ω t => DetStructures.Path.timeState t ω
  have hP : Measurable obsP := Measurable.of_eval fun t => measurable_finite_eval N t
  have hS : Measurable obsS := Measurable.of_eval fun t => DetStructures.Path.measurable_timeState t
  apply IsProjectiveLimit.unique
    (P := fun I : Finset ℝ => ((sampleMeasure b x N).map obsS).map I.restrict)
    ?_ (fun _ => rfl)
  intro I
  have hI : Measurable (I.restrict : (ℝ → DetStructures.State N) → (I → DetStructures.State N)) :=
    Measurable.of_eval fun j => measurable_pi_apply j.val
  change ((processMeasure b x).map obsP).map I.restrict =
    ((sampleMeasure b x N).map obsS).map I.restrict
  rw [Measure.map_map hI hP, Measure.map_map hI hS]
  exact processMeasure_finiteSample_observations b x N I

/-- Literal square encoding of each realized triangular prefix. -/
theorem realization_toDetState (ω : TraceDepthTrajectory) (t : ℝ≥0) (N : ℕ) :
    toDetState ((realization ω t).truncate N).val =
      DetStructures.restrict N (eval (t : ℝ) (toPath ω)) := by
  change toDetState (fromDetState (DetStructures.restrict N (eval (t : ℝ) (toPath ω)))) = _
  exact toDetState_fromDetState (eval_admissible (toPath ω) t N)

/-- Full nonnegative-time finite-depth clock law on the concrete realization
space used for the all-time stability argument. -/
theorem realization_finitePathLaw (b : ℕ → Rates) (x : InfiniteArray) (N : ℕ) :
    (depthMeasure b x).map (fun ω (t : ℝ≥0) => toDetState ((realization ω t).truncate N).val) =
      (sampleMeasure b x N).map
        (fun (ω : DetStructures.Path.Sample (DetStructures.State N)) (t : ℝ≥0) =>
          DetStructures.Path.timeState t ω) := by
  let obs : Space → (ℝ → DetStructures.State N) :=
    fun ω t => DetStructures.restrict N (eval t ω)
  let pos : (ℝ → DetStructures.State N) → (ℝ≥0 → DetStructures.State N) :=
    fun f t => f t
  have hobs : Measurable obs := Measurable.of_eval fun t => measurable_finite_eval N t
  have hpos : Measurable pos := Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)
  have hs : Measurable (fun (ω : DetStructures.Path.Sample (DetStructures.State N))
      (t : ℝ) => DetStructures.Path.timeState t ω) :=
    Measurable.of_eval fun t => DetStructures.Path.measurable_timeState t
  have h := congrArg (fun μ : Measure (ℝ → DetStructures.State N) => μ.map pos)
    (processMeasure_finitePathLaw b x N)
  rw [Measure.map_map hpos hobs, Measure.map_map hpos hs,
    processMeasure, Measure.map_map (hpos.comp hobs) measurable_toPath] at h
  convert h using 1
  · congr 1
    funext ω t
    exact realization_toDetState ω t N
  · rfl

end InhomogeneousModels.HeightDualityBirthPath
