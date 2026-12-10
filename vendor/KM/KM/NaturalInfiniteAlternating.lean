module

public import KM.NaturalInfiniteAlternatingTrace
public import KM.Statements

/-! The infinite alternating array with a wall under natural half-line
rates. For each admissible deterministic start, the actual finite-depth
càdlàg path laws form a consistent tower. The rational trace construction
glues the tower and the measurable decoder produces an admissible
infinite-array path at every real time. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.NaturalInfiniteAlternating

open NaturalAlternatingHorizon
open AlternatingProjectivity (restrictState)

theorem naturalHalfLine_of_admissible (R : Rates) (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) : NaturalHalfLine R := by
  simpa only [hL] using hA.2

variable (R : Rates) (hL : R.lattice = .halfLine) (hA : AdmissibleRates R)
variable (a : InfiniteState) (ha : InfiniteAdmissible a)

/-- The prescribed actual càdlàg path of a finite square prefix. -/
def finiteLaw (d : ℕ) : Measure (FinitePath d) :=
  globalLaw R hA.1 hL (naturalHalfLine_of_admissible R hL hA)
    ⟨restrictArray d a, ha d⟩

instance finiteLaw_probability (d : ℕ) : IsProbabilityMeasure (finiteLaw R hL hA a ha d) :=
  globalLaw_probability _ _ _ _ _

theorem finiteLaw_map_prefix {m n : ℕ} (h : m ≤ n) :
    (finiteLaw R hL hA a ha n).map (mapStates (restrictState h)) =
      finiteLaw R hL hA a ha m := by
  exact globalLaw_map_prefix R hA.1 hL (naturalHalfLine_of_admissible R hL hA)
    h ⟨restrictArray n a, ha n⟩

theorem finiteLaw_ae_admissible (d : ℕ) :
    ∀ᵐ f ∂finiteLaw R hL hA a ha d, ∀ t : ℝ, Admissible (PathSpace.eval t f) := by
  let x : LiveState d := ⟨restrictArray d a, ha d⟩
  filter_upwards [globalLaw_ae_admissible R hA.1 hL (naturalHalfLine_of_admissible R hL hA) x,
    globalLaw_ae_nonpos R hA.1 hL (naturalHalfLine_of_admissible R hL hA) x] with f hf hg
  intro t
  by_cases ht : 0 ≤ t
  · exact hf t ht
  · rw [hg t (not_le.mp ht).le]
    exact x.property

theorem finiteLaw_ae_nonpos (d : ℕ) :
    ∀ᵐ f ∂finiteLaw R hL hA a ha d, ∀ t : ℝ, t ≤ 0 → PathSpace.eval t f = PathSpace.eval 0 f := by
  filter_upwards [globalLaw_ae_nonpos R hA.1 hL (naturalHalfLine_of_admissible R hL hA)
    (⟨restrictArray d a, ha d⟩ : LiveState d)] with f hf t ht
  exact (hf t ht).trans (hf 0 le_rfl).symm

theorem finiteTraceLaw_consistent :
    ProjectiveTrace.Consistent (finiteTraceLaw (finiteLaw R hL hA a ha)) := by
  intro d
  rw [finiteTraceLaw, finiteTraceLaw, Measure.map_map (ProjectiveTrace.measurable_traceProject d)
    (traceOfPath_measurable (d+1))]
  have hm := mapStates_measurable (measurable_of_countable (restrictState (Nat.le_succ d)))
  have he : ProjectiveTrace.traceProject d ∘ traceOfPath =
      traceOfPath ∘ mapStates (restrictState (Nat.le_succ d)) := by
    funext f q l i
    have hl : l.val < d+1 := l.isLt.trans (Nat.lt_succ_self d)
    have hi : i.val < d+1 := i.isLt.trans (Nat.lt_succ_self d)
    simp [ProjectiveTrace.traceProject, ProjectiveTrace.projectState, traceOfPath, entry,
      restrictState, hl, hi]
    rfl
  rw [he, ← Measure.map_map (traceOfPath_measurable d) hm,
    finiteLaw_map_prefix R hL hA a ha (Nat.le_succ d)]

/-- Actual probability law on the infinite càdlàg, all-time admissible
array carrier from any deterministic admissible array. -/
def pathLaw : Measure InfiniteArraySpace.Space :=
  gluedLaw (finiteLaw R hL hA a ha)

instance pathLaw_probability : IsProbabilityMeasure (pathLaw R hL hA a ha) :=
  gluedLaw_probability _

/-- Measures on whole finite-depth paths agree exactly. This includes
observations at arbitrary nonnegative and negative real times. -/
theorem pathLaw_map_prefix (d : ℕ) :
    (pathLaw R hL hA a ha).map (finitePrefix d) = finiteLaw R hL hA a ha d :=
  gluedLaw_prefix _ (finiteTraceLaw_consistent R hL hA a ha)
    (finiteLaw_ae_admissible R hL hA a ha) (finiteLaw_ae_nonpos R hL hA a ha) d

theorem pathLaw_unique (ν : Measure InfiniteArraySpace.Space) [IsProbabilityMeasure ν]
    (hν : ∀ d, ν.map (finitePrefix d) = finiteLaw R hL hA a ha d) :
    ν = pathLaw R hL hA a ha :=
  measure_eq_of_finitePrefix_eq (fun d => (hν d).trans (pathLaw_map_prefix R hL hA a ha d).symm)

theorem pathLaw_ae_initial :
    ∀ᵐ f ∂pathLaw R hL hA a ha, InfiniteArraySpace.eval 0 f = a := by
  have h (d : ℕ) : ∀ᵐ f ∂pathLaw R hL hA a ha,
      restrictArray d (InfiniteArraySpace.eval 0 f) = restrictArray d a := by
    have hd : ∀ᵐ f ∂finiteLaw R hL hA a ha d, PathSpace.eval 0 f = restrictArray d a :=
      globalLaw_ae_initial R hA.1 hL (naturalHalfLine_of_admissible R hL hA)
        ⟨restrictArray d a, ha d⟩
    rw [← pathLaw_map_prefix R hL hA a ha d] at hd
    exact ae_of_ae_map (finitePrefix_measurable d).aemeasurable hd
  filter_upwards [ae_all_iff.mpr h] with f hf
  funext l i
  let d := max l i + 1
  exact congrFun (congrFun (hf d) ⟨l, by dsimp [d]; omega⟩) ⟨i, by dsimp [d]; omega⟩

/-- The literal ordered finite-depth cylinder of the infinite process. -/
theorem pathLaw_cylinder {m : ℕ} (d : ℕ) (times : Fin (m+1) → ℝ≥0)
    (hmono : Monotone times) (states : Fin (m+1) → State d)
    (hstates : ∀ j, Admissible (states j)) :
    pathLaw R hL hA a ha
      {f | (fun j => restrictArray d (InfiniteArraySpace.eval (times j) f)) = states} =
      pushBlockMass R (times 0) (restrictArray d a) (states 0) *
        ∏ j : Fin m, pushBlockMass R ((times j.succ : ℝ) - times j.castSucc)
          (states j.castSucc) (states j.succ) := by
  have h := congrArg (fun μ : Measure (FinitePath d) => μ (cylinder times states))
    (pathLaw_map_prefix R hL hA a ha d)
  rw [Measure.map_apply (finitePrefix_measurable d) (cylinder_measurable times states)] at h
  exact h.trans (globalLaw_cylinder R hA.1 hL (naturalHalfLine_of_admissible R hL hA)
    ⟨restrictArray d a, ha d⟩ times hmono states hstates)

/-- Fixed-time law obtained by evaluating the actual infinite process. -/
def fixedTimeLaw (t : ℝ) : Measure InfiniteState :=
  (pathLaw R hL hA a ha).map (InfiniteArraySpace.eval t)

instance fixedTimeLaw_probability (t : ℝ) : IsProbabilityMeasure (fixedTimeLaw R hL hA a ha t) :=
  (Measure.isProbabilityMeasure_map_iff (InfiniteArraySpace.measurable_eval t).aemeasurable).mpr
    (pathLaw_probability R hL hA a ha)

theorem fixedTimeLaw_admissible (t : ℝ) :
    fixedTimeLaw R hL hA a ha t {b | ¬ InfiniteAdmissible b} = 0 := by
  have hB : MeasurableSet {b : InfiniteState | ¬ InfiniteAdmissible b} :=
    InfiniteAlternating.measurableSet_infiniteAdmissible.compl
  rw [fixedTimeLaw, Measure.map_apply (InfiniteArraySpace.measurable_eval t) hB]
  have he : InfiniteArraySpace.eval t ⁻¹' {b | ¬ InfiniteAdmissible b} = ∅ := by
    ext f
    simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
    exact f.property.2.1 t
  rw [he, measure_empty]

theorem fixedTimeLaw_finite (t : ℝ) (ht : 0 ≤ t) (d : ℕ) (b : State d) :
    fixedTimeLaw R hL hA a ha t {z | restrictArray d z = b} =
      pushBlockMass R t (restrictArray d a) b := by
  let T : ℝ≥0 := ⟨t,ht⟩
  let x : LiveState d := ⟨restrictArray d a, ha d⟩
  let A : Set (FinitePath d) := {f | PathSpace.eval t f = b}
  have hA' : MeasurableSet A :=
    measurableSet_eq_fun (PathSpace.measurable_eval t) measurable_const
  rw [fixedTimeLaw, Measure.map_apply (InfiniteArraySpace.measurable_eval t)
    (measurableSet_eq_fun (InfiniteArrayDecode.measurable_restrictArray d) measurable_const)]
  change pathLaw R hL hA a ha (finitePrefix d ⁻¹' A) = _
  rw [← Measure.map_apply (finitePrefix_measurable d) hA',
    pathLaw_map_prefix R hL hA a ha d]
  have hc : clampPath T ⁻¹' A = A := by
    ext f
    change PathSpace.eval (clamp T t) f = b ↔ PathSpace.eval t f = b
    rw [clamp_eq T ht le_rfl]
  have he := congrArg (fun μ : Measure (FinitePath d) => μ A)
    (globalLaw_map_clampPath R hA.1 hL (naturalHalfLine_of_admissible R hL hA) T x)
  rw [Measure.map_apply (clampPath_measurable T) hA', hc] at he
  exact he.trans (law_endpoint R hA.1 hL T x.val b)

                                                                      
                                                   
theorem fixedTimeLaw_packedLaw (t : ℝ) (ht : 0 ≤ t) :
    PackedLaw R t (fixedTimeLaw R hL hA InfiniteArraySpace.packedInfinite
      InfiniteArraySpace.packedInfinite_admissible t) := by
  refine ⟨inferInstance, fixedTimeLaw_admissible R hL hA _ _ t, ?_⟩
  intro d b
  exact fixedTimeLaw_finite R hL hA _ _ t ht d b

include hL hA in
                                                                    
                                                   
theorem packedLawExistence : PackedLawExistence R := by
  intro t ht
  refine ⟨_, fixedTimeLaw_packedLaw R hL hA t ht, ?_⟩
  intro ν hν
  exact InfiniteArrayUniqueness.packedLaw_unique hν (fixedTimeLaw_packedLaw R hL hA t ht)

#print axioms pathLaw_probability
#print axioms pathLaw_map_prefix
#print axioms pathLaw_unique
#print axioms pathLaw_ae_initial
#print axioms pathLaw_cylinder
#print axioms fixedTimeLaw_packedLaw
#print axioms packedLawExistence

end KM.NaturalInfiniteAlternating
