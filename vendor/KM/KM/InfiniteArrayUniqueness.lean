module

public import KM.InfiniteArraySpace
public import KM.ProjectiveTrace
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Data.Finset.Sort

                                                                           
                                                                
                                          
                                                                          
                                                 
                                                         
                                                                                   
                                                                                
                                                                   
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory
open scoped NNReal
namespace KM.InfiniteArrayUniqueness
open KM.InfiniteArraySpace
open KM.ProjectiveTrace

theorem measurable_restrictArray (N : ℕ) : Measurable (KM.restrictArray N) := by
  apply measurable_to_countable'
  intro a
  have he : {b : InfiniteState | KM.restrictArray N b = a} =
      ⋂ l : Fin N, ⋂ i : Fin N, {b : InfiniteState | b l.val i.val = a l i} := by
    ext b
    simp [KM.restrictArray, funext_iff]
  change MeasurableSet {b : InfiniteState | KM.restrictArray N b = a}
  rw [he]
  exact MeasurableSet.iInter (fun l => MeasurableSet.iInter (fun i =>
    measurableSet_eq_fun ((measurable_pi_apply i.val).comp (measurable_pi_apply l.val)) measurable_const))

theorem measurable_finite_eval (N : ℕ) (t : ℝ) :
    Measurable (fun ω : Space => KM.restrictArray N (eval t ω)) :=
  (measurable_restrictArray N).comp (measurable_eval t)

theorem projectState_restrictArray (M N : ℕ) (hMN : M ≤ N) (a : InfiniteState) :
    projectState M (KM.restrictArray N a) = KM.restrictArray M a := by
  funext l i
  have hl : l.val < N := lt_of_lt_of_le l.isLt hMN
  have hi : i.val < N := lt_of_lt_of_le i.isLt hMN
  simp [projectState, KM.entry, KM.restrictArray, hl, hi]

/-- Apply the same finite square restriction to every observation. -/
def observationRestrict {ι : Type*} (N : ℕ) (v : ι → InfiniteState) : ι → State N :=
  fun j => restrictArray N (v j)

theorem measurable_observationRestrict {ι : Type*} (N : ℕ) :
    Measurable (@observationRestrict ι N) :=
  Measurable.of_eval fun j => (measurable_restrictArray N).comp (measurable_pi_apply j)

def observationCylinders (ι : Type*) : Set (Set (ι → InfiniteState)) :=
  {s | ∃ N : ℕ, ∃ T : Set (ι → State N), MeasurableSet T ∧
    s = observationRestrict N ⁻¹' T}

theorem observationCylinders_measurable {ι : Type*} {s : Set (ι → InfiniteState)}
    (hs : s ∈ observationCylinders ι) : MeasurableSet s := by
  obtain ⟨N, T, hT, rfl⟩ := hs
  exact (measurable_observationRestrict N) hT

theorem observationCylinders_generate (ι : Type*) :
    (inferInstance : MeasurableSpace (ι → InfiniteState)) =
      MeasurableSpace.generateFrom (observationCylinders ι) := by
  apply le_antisymm
  · change (⨆ j : ι, (inferInstance : MeasurableSpace InfiniteState).comap
      (fun v : ι → InfiniteState => v j)) ≤ _
    apply iSup_le
    intro j
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro n
    rw [MeasurableSpace.comap_comp, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro i
    rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
    intro s hs
    apply MeasurableSpace.measurableSet_generateFrom
    let N := max n i + 1
    have hn : n < N := by dsimp [N]; omega
    have hi : i < N := by dsimp [N]; omega
    refine ⟨N, {a : ι → State N | a j ⟨n, hn⟩ ⟨i, hi⟩ ∈ s}, ?_, rfl⟩
    have hobs : Measurable (fun a : ι → State N => a j) := measurable_pi_apply j
    have hrow : Measurable (fun a : State N => a (⟨n, hn⟩ : Fin N)) := measurable_of_countable _
    have hentry : Measurable (fun a : Fin N → ℕ => a (⟨i, hi⟩ : Fin N)) := measurable_pi_apply _
    exact (hentry.comp (hrow.comp hobs)) hs
  · exact MeasurableSpace.generateFrom_le (fun _ hs => observationCylinders_measurable hs)

theorem observationCylinders_isPiSystem (ι : Type*) :
    IsPiSystem (observationCylinders ι) := by
  intro s hs t ht _
  obtain ⟨M, S, hS, rfl⟩ := hs
  obtain ⟨N, T, hT, rfl⟩ := ht
  let pM : (ι → State (max M N)) → (ι → State M) := fun a j => projectState M (a j)
  let pN : (ι → State (max M N)) → (ι → State N) := fun a j => projectState N (a j)
  have hm : Measurable pM := Measurable.of_eval fun j =>
    (measurable_projectState M (max M N)).comp (measurable_pi_apply j)
  have hn : Measurable pN := Measurable.of_eval fun j =>
    (measurable_projectState N (max M N)).comp (measurable_pi_apply j)
  refine ⟨max M N, pM ⁻¹' S ∩ pN ⁻¹' T, (hm hS).inter (hn hT), ?_⟩
  have heM : pM ∘ observationRestrict (max M N) = observationRestrict M := by
    funext v j
    exact projectState_restrictArray M (max M N) (le_max_left M N) (v j)
  have heN : pN ∘ observationRestrict (max M N) = observationRestrict N := by
    funext v j
    exact projectState_restrictArray N (max M N) (le_max_right M N) (v j)
  simp only [Set.preimage_inter, ← Set.preimage_comp, heM, heN]

/-- Common-depth joint restrictions determine all array observations. -/
theorem observationMeasure_ext {ι : Type*} {μ ν : Measure (ι → InfiniteState)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ N, μ.map (observationRestrict N) = ν.map (observationRestrict N)) : μ = ν := by
  apply ext_of_generate_finite (observationCylinders ι) (observationCylinders_generate ι)
    (observationCylinders_isPiSystem ι)
  · intro s hs
    obtain ⟨N, T, hT, rfl⟩ := hs
    rw [← Measure.map_apply (measurable_observationRestrict N) hT,
      ← Measure.map_apply (measurable_observationRestrict N) hT, h N]
  · simp

/-- The pre-zero extension allows ordered real observations to be clipped at zero. -/
theorem eval_max_zero (ω : Space) (t : ℝ) : eval (max t 0) ω = eval t ω := by
  by_cases ht : t ≤ 0
  · rw [max_eq_right ht]
    exact (ω.property.2.2 t ht).symm
  · rw [max_eq_left (le_of_not_ge ht)]

/-- All finite sets of real times have the same finite-depth joint distribution. -/
theorem processLaw_finite_observations {E : BoundedPaths.Environment} {μ ν : Measure Space}
    (hμ : ProcessLaw E μ) (hν : ProcessLaw E ν) (N : ℕ) (I : Finset ℝ) :
    μ.map (fun (ω : Space) (j : I) => restrictArray N (eval j.val ω)) =
      ν.map (fun (ω : Space) (j : I) => restrictArray N (eval j.val ω)) := by
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure ν := hν.1
  by_cases hI : I.Nonempty
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hI)
    let e : Fin (n+1) ≃o I := I.orderIsoOfFin hn
    let times : Fin (n+1) → ℝ≥0 := fun j => ⟨max (e j).val 0, le_max_right _ _⟩
    have hmono : Monotone times := fun i j hij => max_le_max (e.monotone hij) le_rfl
    let obs : Space → (Fin (n+1) → State N) :=
      fun ω j => restrictArray N (eval (times j) ω)
    have hobs : Measurable obs :=
      Measurable.of_eval fun j => measurable_finite_eval N (times j)
    have hm : μ.map obs = ν.map obs := by
      apply Measure.ext_of_singleton
      intro a
      rw [Measure.map_apply hobs (measurableSet_singleton a),
        Measure.map_apply hobs (measurableSet_singleton a)]
      exact (hμ.2 N n times hmono a).trans (hν.2 N n times hmono a).symm
    let inv : (Fin (n+1) → State N) → (I → State N) := fun a q => a (e.symm q)
    have hinv : Measurable inv := Measurable.of_eval fun q => measurable_pi_apply _
    have hi : inv ∘ obs = (fun (ω : Space) (j : I) => restrictArray N (eval j.val ω)) := by
      funext ω j
      change restrictArray N (eval (max (e (e.symm j)).val 0) ω) =
        restrictArray N (eval j.val ω)
      simp only [OrderIso.apply_symm_apply, eval_max_zero]
    rw [← hi, ← Measure.map_map hinv hobs, ← Measure.map_map hinv hobs, hm]
  · have : IsEmpty I := ⟨fun q => hI ⟨q.val, q.property⟩⟩
    apply Measure.ext_of_singleton
    intro a
    have he : ({a} : Set (I → State N)) = Set.univ := Set.eq_univ_of_forall fun b =>
      Set.mem_singleton_iff.mpr (Subsingleton.elim b a)
    simp [he]

/-- The ordered nonnegative finite-depth laws determine the entire law on genuine
càdlàg array paths, with no construction premise or initial consistency assumption. -/
theorem processLaw_unique {E : BoundedPaths.Environment}
    {μ ν : Measure Space} (hμ : ProcessLaw E μ) (hν : ProcessLaw E ν) : μ = ν := by
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure ν := hν.1
  let coePath : Space → (ℝ → InfiniteState) := Subtype.val
  have hc : Measurable coePath := measurable_subtype_coe
  have hm : μ.map coePath = ν.map coePath := by
    apply IsProjectiveLimit.unique
      (P := fun I : Finset ℝ => (ν.map coePath).map I.restrict) ?_ (fun _ => rfl)
    intro I
    apply observationMeasure_ext
    intro N
    have hI : Measurable (I.restrict : (ℝ → InfiniteState) → (I → InfiniteState)) :=
      Measurable.of_eval fun j => measurable_pi_apply j.val
    simp only [Measure.map_map (measurable_observationRestrict N) hI,
      Measure.map_map ((measurable_observationRestrict N).comp hI) hc]
    exact processLaw_finite_observations hμ hν N I
  apply Measure.ext
  intro s hs
  obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  rw [← Measure.map_apply hc hT, ← Measure.map_apply hc hT, hm]

/-- Common-depth restrictions determine any probability measure on arrays. -/
theorem arrayMeasure_ext {μ ν : Measure InfiniteState}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ N, μ.map (KM.restrictArray N) = ν.map (KM.restrictArray N)) : μ = ν := by
  let lift : InfiniteState → (Unit → InfiniteState) := fun a _ => a
  have hlift : Measurable lift := Measurable.of_eval (fun _ => measurable_id)
  have hm : μ.map lift = ν.map lift := by
    apply observationMeasure_ext
    intro N
    let finiteLift : State N → (Unit → State N) := fun a _ => a
    have hfinite : Measurable finiteLift := Measurable.of_eval (fun _ => measurable_id)
    have hcomp : observationRestrict N ∘ lift = finiteLift ∘ KM.restrictArray N := rfl
    rw [Measure.map_map (measurable_observationRestrict N) hlift,
      Measure.map_map (measurable_observationRestrict N) hlift, hcomp,
      ← Measure.map_map hfinite (measurable_restrictArray N),
      ← Measure.map_map hfinite (measurable_restrictArray N), h N]
  have hr := congrArg (fun m : Measure (Unit → InfiniteState) => m.map (fun a => a ())) hm
  rw [Measure.map_map (measurable_pi_apply ()) hlift,
    Measure.map_map (measurable_pi_apply ()) hlift] at hr
  change μ.map id = ν.map id at hr
  simpa only [Measure.map_id] using hr

                                                                         
                                                                                 
theorem packedLaw_unique {R : Rates} {t : ℝ} {μ ν : Measure InfiniteState}
    (hμ : KM.PackedLaw R t μ) (hν : KM.PackedLaw R t ν) : μ = ν := by
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure ν := hν.1
  apply arrayMeasure_ext
  intro N
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (measurable_restrictArray N) (measurableSet_singleton a),
    Measure.map_apply (measurable_restrictArray N) (measurableSet_singleton a)]
  exact (hμ.2.2 N a).trans (hν.2.2 N a).symm

end KM.InfiniteArrayUniqueness
