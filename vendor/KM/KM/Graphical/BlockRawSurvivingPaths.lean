module

public import KM.Graphical.BlockRawProcesses

/-! The surviving restriction of each raw cemetery law agrees with the
shared-clock law on the complete closed observation interval. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace KM.Graphical.BlockRawPath

open BlockKernels BlockRawKernel BlockRawHistory BlockRawFiniteLaw BlockRawSurvivorLaw
  BlockDoobPathHistory

/-- Closed-horizon finite-dimensional agreement gives equality of the
complete surviving path laws on the interval. -/
theorem survivingPast_eq_of_fdd {α : Type*} [Countable α] [TopologicalSpace (Option α)]
    [DiscreteTopology (Option α)] [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)]
    (P : ℝ≥0 → Option α → PMF (Option α)) (a : α) (T : ℝ≥0)
    (μ ν : Measure (PathSpace.Space (Option α))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ha : ∀ᵐ f ∂μ, Absorbing f)
    (hfdd : ∀ {m : ℕ} (times : Fin m → ℝ≥0), StrictMono times → ∀ z : Fin m → Option α,
      μ {f | ∀ i, PathSpace.eval (times i : ℝ) f = z i} =
        historyPMF P (some a) (durations 0 (List.ofFn times)) (List.ofFn z))
    (hgrid : ∀ {m : ℕ} (times : Fin (m+1) → ℝ≥0), StrictMono times →
      times (Fin.last m) = T →
      (tupleMeasure P (some a) times).restrict {z | ∀ i, z i ≠ none} =
        ν.map (fun f i => PathSpace.eval (times i : ℝ) f)) :
    (μ.restrict {f | PathSpace.eval (T:ℝ) f ≠ none}).map (fullPast T) = ν.map (fullPast T) := by
  classical
  let μlive := μ.restrict {f | PathSpace.eval (T:ℝ) f ≠ none}
  change μlive.map (fullPast T) = ν.map (fullPast T)
  apply IsProjectiveLimit.unique (P := fun I : Finset (Set.Iic T) => (ν.map (fullPast T)).map I.restrict)
    ?_ (fun _ => rfl)
  intro I
  let endpoint : Set.Iic T := ⟨T, le_rfl⟩
  let J := insert endpoint I
  have hJ : J.card ≠ 0 := Finset.card_ne_zero.mpr ⟨endpoint, Finset.mem_insert_self _ _⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hJ
  let e : Fin (m+1) ≃o J := J.orderIsoOfFin hm
  let times : Fin (m+1) → ℝ≥0 := fun i => (e i).val.val
  have ht : StrictMono times := fun i j hij => e.strictMono hij
  have hlast : times (Fin.last m) = T := by
    obtain ⟨i, hi⟩ := e.surjective ⟨endpoint, by simp [J]⟩
    have hi' : times i = T := congrArg (fun x : J => x.val.val) hi
    exact le_antisymm (e (Fin.last m)).val.property (hi'.symm.trans_le (ht.monotone (Fin.le_last i)))
  let evals (f : PathSpace.Space (Option α)) (i : Fin (m+1)) := PathSpace.eval (times i : ℝ) f
  have hme : Measurable evals := Measurable.of_eval fun i => PathSpace.measurable_eval (times i : ℝ)
  have hmt : μ.map evals = tupleMeasure P (some a) times := by
    apply Measure.ext_of_singleton
    intro z
    rw [Measure.map_apply hme (measurableSet_singleton _), tupleMeasure_atom P (some a) times ht z]
    change μ {f | evals f = z} = _
    simpa only [funext_iff, evals] using hfdd times ht z
  have hsets : {f | PathSpace.eval (T:ℝ) f ≠ none} =ᵐ[μ] evals ⁻¹' {z | ∀ i, z i ≠ none} := by
    filter_upwards [ha] with f hf
    change (PathSpace.eval (T:ℝ) f ≠ none) = (∀ i, PathSpace.eval (times i : ℝ) f ≠ none)
    apply propext
    constructor
    · intro hT i hn
      exact hT (hf _ _ (by exact_mod_cast (ht.monotone (Fin.le_last i)).trans_eq hlast) hn)
    · intro h
      simpa only [hlast] using h (Fin.last m)
  have hsetm : MeasurableSet {z : Fin (m+1) → Option α | ∀ i, z i ≠ none} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    change MeasurableSet ((fun z : Fin (m+1) → Option α => z i) ⁻¹' {none})ᶜ
    exact ((measurable_pi_apply i) (measurableSet_singleton none)).compl
  have hcols : μlive.map evals = ν.map evals := by
    change (μ.restrict _).map evals = ν.map evals
    rw [Measure.restrict_congr_set hsets, ← Measure.restrict_map hme hsetm, hmt]
    exact hgrid times ht hlast
  let embed (j : I) : J := ⟨j.val, Finset.mem_insert_of_mem j.property⟩
  let project (z : Fin (m+1) → Option α) (j : I) := z (e.symm (embed j))
  have hmp : Measurable project :=
    Measurable.of_eval fun j => measurable_pi_apply (e.symm (embed j))
  have hcomp : I.restrict ∘ fullPast (α := Option α) T = project ∘ evals := by
    funext f j
    change PathSpace.eval (j.val.val : ℝ) f = PathSpace.eval (times (e.symm (embed j)) : ℝ) f
    simp only [times, OrderIso.apply_symm_apply, embed]
  change (μlive.map (fullPast T)).map I.restrict = (ν.map (fullPast T)).map I.restrict
  simp_rw [Measure.map_map (Finset.measurable_restrict I) (fullPast_measurable T), hcomp,
    ← Measure.map_map hmp hme, hcols]

theorem upPathLaw_survivingPast (R : Rates) (hA : AdmissibleRates R) {n : ℕ} (a : UpState R n)
    (T : ℝ≥0) :
    ((upPathLaw R hA a).restrict {f | PathSpace.eval (T:ℝ) f ≠ none}).map (fullPast T) =
      (upSurvivalLaw R hA T a).map (fullPast T) := by
  refine survivingPast_eq_of_fdd (upRow R hA) a T _ _ (ae_upPathLaw_absorbing R hA a)
    (upPathLaw_fdd R hA a) ?_
  intro m times ht hlast
  simpa only [hlast] using up_finite_live_restriction R hA a times ht

theorem samePathLaw_survivingPast (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (a : SameState R n) (T : ℝ≥0) :
    ((samePathLaw R hA a).restrict {f | PathSpace.eval (T:ℝ) f ≠ none}).map (fullPast T) =
      (sameSurvivalLaw R hA T a).map (fullPast T) := by
  refine survivingPast_eq_of_fdd (sameRow R hA) a T _ _ (ae_samePathLaw_absorbing R hA a)
    (samePathLaw_fdd R hA a) ?_
  intro m times ht hlast
  simpa only [hlast] using same_finite_live_restriction R hA a times ht

end KM.Graphical.BlockRawPath
