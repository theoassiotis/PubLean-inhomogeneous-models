module

public import DetStructures.ArrayPath.Finite
public import DetStructures.Multilevel.Evolution.Prefix
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Data.Finset.Sort

/-! Projective consistency of the full rational push-block path laws. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators NNReal
namespace DetStructures.ArrayPath

/-- Project every rational observation to the lower square. -/
def traceProject (M : ℕ) {N : ℕ} (v : Trace N) : Trace M :=
  fun q => project M (v q)

theorem measurable_traceProject (M : ℕ) {N : ℕ} : Measurable (@traceProject M N) :=
  Measurable.of_eval fun q => (measurable_of_countable (project M)).comp (measurable_pi_apply q)

@[simp] theorem traceProject_self (N : ℕ) (v : Trace N) : traceProject N v = v := by
  funext q n i
  simp [traceProject, project, entry]

/-- Ordered cylinders determine the law on all rational observations.
The times here can be negative; sorting does not discard any coordinates. -/
theorem traceMeasure_ext {N : ℕ} {μ ν : Measure (Trace N)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (n : ℕ) (times : Fin (n+1) → ℚ), Monotone times →
      ∀ a : Fin (n+1) → State N,
        μ {v | (fun j => v (times j)) = a} = ν {v | (fun j => v (times j)) = a}) :
    μ = ν := by
  apply IsProjectiveLimit.unique (P := fun I : Finset ℚ => ν.map I.restrict) ?_
    (fun _ => rfl)
  intro I
  by_cases hI : I.Nonempty
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hI)
    let e : Fin (n+1) ≃o I := I.orderIsoOfFin hn
    let times : Fin (n+1) → ℚ := fun j => (e j).val
    have hmono : Monotone times := fun _ _ hij => e.monotone hij
    let obs : Trace N → (Fin (n+1) → State N) := fun v j => v (times j)
    have hobs : Measurable obs := Measurable.of_eval fun j => measurable_pi_apply _
    have hm : μ.map obs = ν.map obs := by
      apply Measure.ext_of_singleton
      intro a
      rw [Measure.map_apply hobs (measurableSet_singleton a),
        Measure.map_apply hobs (measurableSet_singleton a)]
      exact h n times hmono a
    let inv : (Fin (n+1) → State N) → (I → State N) := fun a q => a (e.symm q)
    have hinv : Measurable inv := Measurable.of_eval fun q => measurable_pi_apply _
    have hi : inv ∘ obs = I.restrict := by
      funext v q
      simp [inv, obs, times]
    change μ.map I.restrict = ν.map I.restrict
    rw [← hi, ← Measure.map_map hinv hobs, ← Measure.map_map hinv hobs, hm]
  · have : IsEmpty I := ⟨fun q => hI ⟨q.val, q.property⟩⟩
    apply Measure.ext_of_singleton
    intro a
    have he : ({a} : Set (I → State N)) = Set.univ := Set.eq_univ_of_forall fun b =>
      Set.mem_singleton_iff.mpr (Subsingleton.elim b a)
    simp [he]

/-- The real counting density of a mapped PMF is its counting pushforward. -/
theorem pmf_map_toReal {α β : Type*} (ρ : PMF α) (π : α → β) (b : β) :
    ((ρ.map π) b).toReal = countingPushforward π (fun a => (ρ a).toReal) b := by
  rw [PMF.map_apply, countingPushforward]
  have hne : ∀ a : α, (if b = π a then ρ a else 0) ≠ ∞ := by
    intro a
    split_ifs <;> simp [ρ.apply_ne_top]
  rw [ENNReal.tsum_toReal_eq hne]
  apply tsum_congr
  intro a
  by_cases ha : π a = b
  · simp [ha]
  · simp [ha, Ne.symm ha]

/-- Full projected finite-time laws of the actual sample measure.
This uses the strong-lumping identity at every transition of the observed path. -/
theorem finiteSampleMeasure_projected_fdd (E : Environment) {M N : ℕ} (hMN : M ≤ N)
    (ρ : PMF (State N)) {n : ℕ} (times : Fin (n+1) → ℝ≥0)
    (hmono : Monotone times) (b : Fin (n+1) → State M) :
    finiteSampleMeasure E N ρ
      {ω | (fun j => project M (Path.timeState (times j) ω)) = b} =
    finiteSampleMeasure E M (ρ.map (project M))
      {ω | (fun j => Path.timeState (times j) ω) = b} := by
  let obs : Path.Sample (State N) → (Fin (n+1) → State N) :=
    fun ω j => Path.timeState (times j) ω
  have hobs : Measurable obs := Measurable.of_eval fun j => Path.measurable_timeState _
  let π : (Fin (n+1) → State N) → (Fin (n+1) → State M) :=
    fun a j => project M (a j)
  have hπ : Measurable π := measurable_of_countable _
  let S : Set (Fin (n+1) → State N) := π ⁻¹' {b}
  have hS : MeasurableSet S := hπ (measurableSet_singleton b)
  have hs := MarkovFunctions.fdd_projection_lumping_hasSum (project M)
    (pushBlock E N) (pushBlock E M)
    (pushBlock_countingProbability E N) (pushBlock_countingProbability E M)
    (fun t ht a b => by
      convert Multilevel.Evolution.pushBlock_projection_hasSum E hMN t ht a b using 1
      funext a'
      by_cases hh : project M a' = b <;> simp [hh])
    (pmf_toReal_countingProbability ρ) n (fun j => (times j : ℝ))
    (fun j => (times j).coe_nonneg) (fun _ _ hij => hmono hij) b
  have hd : ∀ a : Fin (n+1) → State N,
      ((finiteSampleMeasure E N ρ).map obs) {a} =
        ENNReal.ofReal (fdd (pushBlock E N) (fun x => (ρ x).toReal)
          (fun j => (times j : ℝ)) a) := by
    intro a
    rw [Measure.map_apply hobs (measurableSet_singleton a)]
    exact finiteSampleMeasure_fdd E N ρ times hmono a
  have hfiltered : ∀ a : Fin (n+1) → State N,
      0 ≤ if π a = b then fdd (pushBlock E N) (fun x => (ρ x).toReal)
        (fun j => (times j : ℝ)) a else 0 := by
    intro a
    split_ifs
    · exact (MarkovFunctions.fdd_countingProbability (pushBlock E N) (pushBlock_countingProbability E N)
        (pmf_toReal_countingProbability ρ) n (fun j => (times j : ℝ))
        (fun j => (times j).coe_nonneg) (fun _ _ hij => hmono hij)).1 a
    · exact le_rfl
  calc
    _ = ((finiteSampleMeasure E N ρ).map obs) S := by
      rw [Measure.map_apply hobs hS]
      rfl
    _ = ∑' a, S.indicator (fun a => ((finiteSampleMeasure E N ρ).map obs) {a}) a :=
      (Measure.tsum_indicator_apply_singleton _ S hS).symm
    _ = ∑' a, ENNReal.ofReal (if π a = b then
        fdd (pushBlock E N) (fun x => (ρ x).toReal) (fun j => (times j : ℝ)) a else 0) := by
      apply tsum_congr
      intro a
      by_cases ha : π a = b <;> simp [S, ha, hd]
    _ = ENNReal.ofReal (fdd (pushBlock E M)
        (countingPushforward (project M) (fun x => (ρ x).toReal))
        (fun j => (times j : ℝ)) b) := by
      have hs' : HasSum (fun a : Fin (n+1) → State N =>
          if π a = b then fdd (pushBlock E N) (fun x => (ρ x).toReal)
            (fun j => (times j : ℝ)) a else 0)
          (fdd (pushBlock E M) (countingPushforward (project M) (fun x => (ρ x).toReal))
            (fun j => (times j : ℝ)) b) := by
        convert hs using 1
        funext a
        by_cases hh : π a = b <;> simp [π] at hh ⊢
      rw [← ENNReal.ofReal_tsum_of_nonneg hfiltered hs'.summable, hs'.tsum_eq]
    _ = _ := by
      rw [finiteSampleMeasure_fdd E M (ρ.map (project M)) times hmono]
      congr 2
      funext a
      exact (pmf_map_toReal ρ (project M) a).symm

/-- Projection of the actual full rational trace law, for every initial PMF.
All finite joint observations, including the constant extension before zero,
are matched before invoking uniqueness on the product sigma algebra. -/
theorem finiteTraceMeasure_project (E : Environment) {M N : ℕ} (hMN : M ≤ N)
    (ρ : PMF (State N)) :
    (finiteTraceMeasure E N ρ).map (traceProject M) =
      finiteTraceMeasure E M (ρ.map (project M)) := by
  apply traceMeasure_ext
  intro n times hmono b
  let clipped : Fin (n+1) → ℝ≥0 := fun j => ⟨max (times j : ℝ) 0, le_max_right _ _⟩
  have hclipped : Monotone clipped := by
    intro i j hij
    exact max_le_max (by exact_mod_cast hmono hij) le_rfl
  have hobs : Measurable (fun v : Trace M => fun j => v (times j)) :=
    Measurable.of_eval fun j => measurable_pi_apply _
  have hB : MeasurableSet {v : Trace M | (fun j => v (times j)) = b} :=
    hobs (measurableSet_singleton b)
  rw [Measure.map_apply (measurable_traceProject M) hB]
  have hpre : MeasurableSet ((traceProject M : Trace N → Trace M) ⁻¹' {v : Trace M | (fun j => v (times j)) = b}) :=
    (measurable_traceProject M) hB
  rw [finiteTraceMeasure, finiteTraceMeasure,
    Measure.map_apply (measurable_traceOfSample N) hpre,
    Measure.map_apply (measurable_traceOfSample M) hB]
  have hN : traceOfSample ⁻¹' (traceProject M ⁻¹'
      {v : Trace M | (fun j => v (times j)) = b}) =
      {ω : Path.Sample (State N) |
        (fun j => project M (Path.timeState (clipped j) ω)) = b} := by
    ext ω
    change ((fun j => project M (Path.timeState (times j) ω)) = b ↔
      (fun j => project M (Path.timeState (max (times j : ℝ) 0) ω)) = b)
    simp only [timeState_max_zero]
  have hM : traceOfSample ⁻¹' {v : Trace M | (fun j => v (times j)) = b} =
      {ω : Path.Sample (State M) | (fun j => Path.timeState (clipped j) ω) = b} := by
    ext ω
    change ((fun j => Path.timeState (times j) ω) = b ↔
      (fun j => Path.timeState (max (times j : ℝ) 0) ω) = b)
    simp only [timeState_max_zero]
  rw [hN, hM]
  exact finiteSampleMeasure_projected_fdd E hMN ρ clipped hclipped b

/-- Compatibility of adjacent initial laws under the actual square projection. -/
def InitialConsistent (ρ : ∀ N, PMF (State N)) : Prop :=
  ∀ N, (ρ (N+1)).map (project N) = ρ N

theorem InitialConsistent.map_project {ρ : ∀ N, PMF (State N)}
    (hρ : InitialConsistent ρ) {M N : ℕ} (hMN : M ≤ N) :
    (ρ N).map (project M) = ρ M := by
  induction N, hMN using Nat.le_induction with
  | base =>
    have he : (project M : State M → State M) = id := by
      funext a n i
      simp [project, entry]
    rw [he, PMF.map_id]
  | succ N hMN ih =>
    calc
      (ρ (N+1)).map (project M) = ((ρ (N+1)).map (project N)).map (project M) := by
        rw [PMF.map_comp]
        congr 1
        funext a
        exact (project_project hMN a).symm
      _ = (ρ N).map (project M) := by rw [hρ N]
      _ = ρ M := ih

/-- Every lower-depth full path law is the pushforward of every higher-depth law. -/
theorem finiteTraceMeasure_consistent (E : Environment) (ρ : ∀ N, PMF (State N))
    (hρ : InitialConsistent ρ) {M N : ℕ} (hMN : M ≤ N) :
    (finiteTraceMeasure E N (ρ N)).map (traceProject M) =
      finiteTraceMeasure E M (ρ M) := by
  rw [finiteTraceMeasure_project E hMN, hρ.map_project hMN]

/-- Adjacent-depth form used by the probability-kernel tower. -/
theorem finiteTraceMeasure_succ (E : Environment) (ρ : ∀ N, PMF (State N))
    (hρ : InitialConsistent ρ) (N : ℕ) :
    (finiteTraceMeasure E (N+1) (ρ (N+1))).map (traceProject N) =
      finiteTraceMeasure E N (ρ N) :=
  finiteTraceMeasure_consistent E ρ hρ (Nat.le_succ N)

end DetStructures.ArrayPath
