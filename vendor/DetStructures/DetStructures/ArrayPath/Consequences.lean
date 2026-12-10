module

public import DetStructures.ArrayPath.Space
public import DetStructures.ArrayPath.Consistency
public import DetStructures.ArrayPath.Finite.Decode
public import DetStructures.ArrayPath.Uniqueness
public import DetStructures.Main

/-! Initial laws and packed determinantal marginals of the actual array process.
All conclusions refer to the specified process measure on genuine paths. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
namespace DetStructures.ArrayPath

/-- The packed initial family, at every finite depth. -/
def packedFamily (N : ℕ) : PMF (State N) := PMF.pure (packed N)

theorem packedFamily_consistent : InitialConsistent packedFamily := by
  intro N
  simp [packedFamily, PMF.pure_map, packed_project (Nat.le_succ N)]

theorem packedFamily_supported (N : ℕ) : SupportedAdmissible (packedFamily N) := by
  intro a ha
  have he : a = packed N := by
    by_contra hne
    exact ha (PMF.pure_apply_of_ne _ _ hne)
  rw [he]
  exact packed_admissible N

/-- Restriction of one fixed initial infinite array. -/
def deterministicFamily (a : InfiniteState) (N : ℕ) : PMF (State N) :=
  PMF.pure (restrict N a)

theorem deterministicFamily_consistent (a : InfiniteState) :
    InitialConsistent (deterministicFamily a) := by
  intro N
  simp [deterministicFamily, PMF.pure_map, project_restrict (Nat.le_succ N)]

theorem deterministicFamily_supported (a : InfiniteState) (ha : InfiniteAdmissible a)
    (N : ℕ) : SupportedAdmissible (deterministicFamily a N) := by
  intro b hb
  have he : b = restrict N a := by
    by_contra hne
    exact hb (PMF.pure_apply_of_ne _ _ hne)
  rw [he]
  exact ha N

/-- Every finite prefix at zero has exactly the specified initial PMF. -/
theorem processLaw_initial {E : Environment} {ρ : (N : ℕ) → PMF (State N)}
    {μ : Measure Space} (h : ProcessLaw E ρ μ) (N : ℕ) :
    μ.map (fun ω => restrict N (eval 0 ω)) = (ρ N).toMeasure := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (measurable_finite_eval N 0) (measurableSet_singleton a),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  have hf := h.2 N 0 (fun _ => (0 : ℝ≥0)) monotone_const (fun _ => a)
  have he : {ω : Space | (fun _ : Fin 1 => restrict N (eval 0 ω)) = (fun _ => a)} =
      (fun ω => restrict N (eval 0 ω)) ⁻¹' {a} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  simp only [NNReal.coe_zero] at hf
  rw [he] at hf
  simpa [fdd, pushBlock_zero, delta, ENNReal.ofReal_toReal ((ρ N).apply_ne_top a)] using hf

                                                                          
                         
theorem processLaw_packedLaw {E : Environment} {μ : Measure Space}
    (h : ProcessLaw E packedFamily μ) (t : ℝ) (ht : 0 ≤ t) :
    PackedLaw E t (μ.map (eval t)) := by
  let : IsProbabilityMeasure μ := h.1
  refine ⟨inferInstance, fun N a => ?_⟩
  change (μ.map (eval t)) (restrict N ⁻¹' {a}) = _
  rw [Measure.map_apply (measurable_eval t)
    ((measurable_restrict N) (measurableSet_singleton a))]
  change μ {ω | restrict N (eval t ω) = a} = _
  have hf := h.2 N 0 (fun _ => (⟨t, ht⟩ : ℝ≥0)) monotone_const (fun _ => a)
  change μ {ω | (fun _ : Fin 1 => restrict N (eval t ω)) = (fun _ => a)} =
    ENNReal.ofReal (fdd (pushBlock E N) (fun b => (packedFamily N b).toReal)
      (fun _ : Fin 1 => t) (fun _ => a)) at hf
  have he : {ω : Space | (fun _ : Fin 1 => restrict N (eval t ω)) = (fun _ => a)} =
      {ω : Space | restrict N (eval t ω) = a} := by
    ext ω
    exact ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  rw [he] at hf
  simpa [packedFamily, fdd, PMF.pure_apply, apply_ite ENNReal.toReal] using hf

/-- The literal contour kernel gives the correlations of each actual packed
process marginal, by the established Theorem 1.7. -/
theorem processLaw_packed_correlations {E : Environment} {μ : Measure Space}
    (h : ProcessLaw E packedFamily μ) (t : ℝ) (ht : 0 ≤ t)
    (R r : ℝ) (hcontours : GoodContours E R r) :
    Correlations (μ.map (eval t)) (kernel E t R r) :=
  (theorem17 E t ht).2 _ (processLaw_packedLaw h t ht) R r hcontours

/-- Every finite set of real-time finite-depth observations has exactly the
law of the actual clock-and-skeleton process, including negative-time extension. -/
theorem processLaw_finiteSample_observations {E : Environment}
    {ρ : (N : ℕ) → PMF (State N)} {μ : Measure Space}
    (h : ProcessLaw E ρ μ) (N : ℕ) (I : Finset ℝ) :
    μ.map (fun (ω : Space) (j : I) => restrict N (eval j.val ω)) =
      (finiteSampleMeasure E N (ρ N)).map
        (fun (ω : Path.Sample (State N)) (j : I) => Path.timeState j.val ω) := by
  let : IsProbabilityMeasure μ := h.1
  by_cases hI : I.Nonempty
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hI)
    let e : Fin (n+1) ≃o I := I.orderIsoOfFin hn
    let times : Fin (n+1) → ℝ≥0 := fun j => ⟨max (e j).val 0, le_max_right _ _⟩
    have hmono : Monotone times := fun i j hij => max_le_max (e.monotone hij) le_rfl
    let obsP : Space → (Fin (n+1) → State N) :=
      fun ω j => restrict N (eval (times j) ω)
    let obsS : Path.Sample (State N) → (Fin (n+1) → State N) :=
      fun ω j => Path.timeState (times j) ω
    have hP : Measurable obsP :=
      Measurable.of_eval fun j => measurable_finite_eval N (times j)
    have hS : Measurable obsS :=
      Measurable.of_eval fun j => Path.measurable_timeState (times j)
    have hm : μ.map obsP = (finiteSampleMeasure E N (ρ N)).map obsS := by
      apply Measure.ext_of_singleton
      intro a
      rw [Measure.map_apply hP (measurableSet_singleton a),
        Measure.map_apply hS (measurableSet_singleton a)]
      exact (h.2 N n times hmono a).trans
        (finiteSampleMeasure_fdd E N (ρ N) times hmono a).symm
    let inv : (Fin (n+1) → State N) → (I → State N) := fun a q => a (e.symm q)
    have hinv : Measurable inv := Measurable.of_eval fun q => measurable_pi_apply _
    have hiP : inv ∘ obsP = (fun (ω : Space) (j : I) => restrict N (eval j.val ω)) := by
      funext ω j
      change restrict N (eval (max (e (e.symm j)).val 0) ω) = restrict N (eval j.val ω)
      simp only [OrderIso.apply_symm_apply, eval_max_zero]
    have hiS : inv ∘ obsS =
        (fun (ω : Path.Sample (State N)) (j : I) => Path.timeState j.val ω) := by
      funext ω j
      change Path.timeState (max (e (e.symm j)).val 0) ω = Path.timeState j.val ω
      simp only [OrderIso.apply_symm_apply, timeState_max_zero]
    rw [← hiP, ← hiS, ← Measure.map_map hinv hP, ← Measure.map_map hinv hS, hm]
  · have : IsEmpty I := ⟨fun q => hI ⟨q.val, q.property⟩⟩
    apply Measure.ext_of_singleton
    intro a
    have he : ({a} : Set (I → State N)) = Set.univ := Set.eq_univ_of_forall fun b =>
      Set.mem_singleton_iff.mpr (Subsingleton.elim b a)
    simp [he]

/-- Each entire finite-depth real path has the actual clock-and-skeleton law,
on the product evaluation sigma algebra. No path-law assumption beyond the
explicit finite-dimensional `ProcessLaw` remains. -/
theorem processLaw_finitePathLaw {E : Environment}
    {ρ : (N : ℕ) → PMF (State N)} {μ : Measure Space}
    (h : ProcessLaw E ρ μ) (N : ℕ) :
    μ.map (fun (ω : Space) (t : ℝ) => restrict N (eval t ω)) =
      (finiteSampleMeasure E N (ρ N)).map
        (fun (ω : Path.Sample (State N)) (t : ℝ) => Path.timeState t ω) := by
  let : IsProbabilityMeasure μ := h.1
  let obsP : Space → (ℝ → State N) := fun ω t => restrict N (eval t ω)
  let obsS : Path.Sample (State N) → (ℝ → State N) := fun ω t => Path.timeState t ω
  have hP : Measurable obsP := Measurable.of_eval fun t => measurable_finite_eval N t
  have hS : Measurable obsS := Measurable.of_eval fun t => Path.measurable_timeState t
  apply IsProjectiveLimit.unique
    (P := fun I : Finset ℝ => ((finiteSampleMeasure E N (ρ N)).map obsS).map I.restrict)
    ?_ (fun _ => rfl)
  intro I
  have hI : Measurable (I.restrict : (ℝ → State N) → (I → State N)) :=
    Measurable.of_eval fun j => measurable_pi_apply j.val
  change (μ.map obsP).map I.restrict =
    ((finiteSampleMeasure E N (ρ N)).map obsS).map I.restrict
  rw [Measure.map_map hI hP, Measure.map_map hI hS]
  exact processLaw_finiteSample_observations h N I

end DetStructures.ArrayPath
