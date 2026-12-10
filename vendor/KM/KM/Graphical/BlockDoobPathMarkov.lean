module

public import KM.Graphical.BlockDoobPath
public import KM.FiniteDimensionalAppend
public import KM.NaturalAlternatingMarkovFiniteHistory

/-! At a deterministic cut, the actual normalized two-level path has the
Markov transition law conditioned on its entire closed past. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace KM.Graphical.BlockDoobPathHistory

open BlockKernels BlockDoobProjection
open AdmissibleDoobHorizon (Eigenfunction)
open DoobUnitPathChain (restrictPath restrictPath_measurable)
open DoobUnitPathChainFiniteHistory (cylinder measurableSet_cylinder)
open NaturalAlternatingMarkov (monotone_snoc)
open FiniteDimensionalAppend (fdd_snoc)

abbrev ClosedPast (α : Type*) (s : ℝ≥0) := Icc (0 : ℝ) (s : ℝ) → Option α

section

variable {α : Type*} [TopologicalSpace (Option α)] [MeasurableSpace (Option α)]
  [MeasurableSingletonClass (Option α)] [Countable α]

omit [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)] [Countable α] in
private theorem event_snoc {m : ℕ} (times : Fin m → ℝ≥0) (states : Fin m → α)
    (u : ℝ≥0) (y : α) :
    DoobUnitPathChainFiniteHistory.cylinder (Fin.snoc times u) (Fin.snoc states y) =
      {f | f ∈ DoobUnitPathChainFiniteHistory.cylinder times states ∧ PathSpace.eval u f = some y} := by
  ext f
  simp only [DoobUnitPathChainFiniteHistory.cylinder, mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨fun i => by simpa only [Fin.snoc_castSucc] using h i.castSucc,
      by simpa only [Fin.snoc_last] using h (Fin.last m)⟩
  · rintro ⟨h,hend⟩ i
    exact Fin.lastCases (by simpa only [Fin.snoc_last] using hend)
      (fun j => by simpa only [Fin.snoc_castSucc] using h j) i

omit [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)] [Countable α]
    [TopologicalSpace (Option α)] in
private theorem fdd_nonneg {m : ℕ} (K : ℝ → α → α → ℝ)
    (hn : ∀ t, 0 ≤ t → ∀ a b, 0 ≤ K t a b) (a : α)
    (u : Fin (m+1) → ℝ≥0) (hu : Monotone u) (z : Fin (m+1) → α) :
    0 ≤ DetStructures.fdd K (DetStructures.delta a) (fun i => (u i : ℝ)) z := by
  rw [DetStructures.Path.fdd_delta]
  apply mul_nonneg (hn _ (u 0).2 _ _)
  apply Finset.prod_nonneg
  intro i _
  exact hn _ (sub_nonneg.mpr (show (u i.castSucc : ℝ) ≤ u i.succ from hu i.castSucc_le_succ)) _ _

omit [MeasurableSingletonClass (Option α)] [Countable α] in
private theorem live_finite_past_endpoint (μ : Measure (Segment α)) (K : ℝ → α → α → ℝ) (a : α)
    (hn : ∀ t, 0 ≤ t → ∀ a b, 0 ≤ K t a b)
    (hfdd : ∀ (m : ℕ) (u : Fin (m+1) → ℝ≥0), Monotone u → ∀ z : Fin (m+1) → α,
      μ (DoobUnitPathChainFiniteHistory.cylinder u z) = ENNReal.ofReal
        (DetStructures.fdd K (DetStructures.delta a) (fun i => (u i : ℝ)) z))
    (s t : ℝ≥0) (z b : α) {m : ℕ} (times : Fin m → ℝ≥0) (hmono : Monotone times)
    (hbound : ∀ i, times i ≤ s) (states : Fin m → α) :
    μ {f | f ∈ DoobUnitPathChainFiniteHistory.cylinder times states ∧ PathSpace.eval s f = some z ∧
        PathSpace.eval ((s : ℝ)+t) f = some b} =
      μ {f | f ∈ DoobUnitPathChainFiniteHistory.cylinder times states ∧ PathSpace.eval s f = some z} *
        ENNReal.ofReal (K t z b) := by
  let u : Fin (m+1) → ℝ≥0 := Fin.snoc times s
  let v : Fin (m+1) → α := Fin.snoc states z
  have hu := monotone_snoc times s hmono hbound
  have huv := monotone_snoc u (s+t) hu (fun i => (hu (Fin.le_last i)).trans
    (by
      change Fin.snoc (α := fun _ => ℝ≥0) times s (Fin.last m) ≤ s+t
      rw [Fin.snoc_last]
      exact le_self_add))
  have hcast : (fun i => ((Fin.snoc (α := fun _ => ℝ≥0) u (s+t) i : ℝ≥0) : ℝ)) =
      Fin.snoc (α := fun _ => ℝ) (fun i => (u i : ℝ)) ((s : ℝ)+t) := by
    funext i
    exact Fin.lastCases (by simp only [Fin.snoc_last, NNReal.coe_add])
      (fun i => by simp only [Fin.snoc_castSucc]) i
  have h := hfdd (m+1) (Fin.snoc u (s+t)) huv (Fin.snoc v b)
  rw [hcast, fdd_snoc, ENNReal.ofReal_mul (fdd_nonneg K hn a u hu v)] at h
  rw [← hfdd m u hu v] at h
  simpa only [u, v, Fin.snoc_last, add_sub_cancel_left, event_snoc, NNReal.coe_add,
    mem_ofPred_eq, and_assoc] using h

/-- Markov conditioning on every measurable event of the complete past of
a live path with the ordered semigroup cylinder laws. -/
theorem full_past_endpoint_of_fdd (μ : Measure (Segment α)) [IsFiniteMeasure μ]
    (K : ℝ → α → α → ℝ) (a : α)
    (hn : ∀ t, 0 ≤ t → ∀ a b, 0 ≤ K t a b)
    (hfdd : ∀ (m : ℕ) (u : Fin (m+1) → ℝ≥0), Monotone u → ∀ z : Fin (m+1) → α,
      μ (DoobUnitPathChainFiniteHistory.cylinder u z) = ENNReal.ofReal
        (DetStructures.fdd K (DetStructures.delta a) (fun i => (u i : ℝ)) z))
    (hlive : ∀ᵐ f ∂μ, ∀ t : ℝ, 0 ≤ t → PathSpace.eval t f ≠ none)
    (s t : ℝ≥0) (z b : α) (C : Set (ClosedPast α s)) (hC : MeasurableSet C) :
    μ {f | restrictPath s f ∈ C ∧ PathSpace.eval s f = some z ∧
        PathSpace.eval ((s : ℝ)+t) f = some b} =
      μ {f | restrictPath s f ∈ C ∧ PathSpace.eval s f = some z} * ENNReal.ofReal (K t z b) := by
  classical
  let P : Set (Segment α) := {f | PathSpace.eval s f = some z}
  let F : Set (Segment α) := {f | PathSpace.eval ((s : ℝ)+t) f = some b}
  let μ₁ := (μ.restrict (P ∩ F)).map (restrictPath s)
  let μ₀ := (μ.restrict P).map (restrictPath s)
  let ν := ENNReal.ofReal (K t z b) • μ₀
  have hm₀ : Measurable (restrictPath (α := α) s) := restrictPath_measurable s
  have hμ₁ {A : Set (ClosedPast α s)} (hA : MeasurableSet A) :
      μ₁ A = μ {f | restrictPath s f ∈ A ∧ PathSpace.eval s f = some z ∧
        PathSpace.eval ((s : ℝ)+t) f = some b} := by
    rw [Measure.map_apply hm₀ hA, Measure.restrict_apply (hA.preimage hm₀)]
    rfl
  have hν {A : Set (ClosedPast α s)} (hA : MeasurableSet A) :
      ν A = μ {f | restrictPath s f ∈ A ∧ PathSpace.eval s f = some z} * ENNReal.ofReal (K t z b) := by
    rw [Measure.smul_apply, Measure.map_apply hm₀ hA, Measure.restrict_apply (hA.preimage hm₀),
      smul_eq_mul, mul_comm]
    rfl
  have : IsFiniteMeasure μ₀ := by dsimp only [μ₀]; infer_instance
  have : IsFiniteMeasure ν := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₀ _)⟩
  have heq : μ₁ = ν := by
    apply IsProjectiveLimit.unique (P := fun I : Finset (Icc (0 : ℝ) (s : ℝ)) => ν.map I.restrict)
      ?_ (fun _ => rfl)
    intro I
    apply Measure.ext_of_singleton
    intro v
    let project : ClosedPast α s → (I → Option α) := I.restrict
    have hm : Measurable project := Finset.measurable_restrict I
    have hv : MeasurableSet ({v} : Set (I → Option α)) := measurableSet_singleton v
    change μ₁.map project {v} = ν.map project {v}
    rw [Measure.map_apply hm hv, Measure.map_apply hm hv, hμ₁ (hm hv), hν (hm hv)]
    by_cases hnone : ∃ i, v i = none
    · obtain ⟨i,hi⟩ := hnone
      have hnull : μ ((project ∘ restrictPath s) ⁻¹' ({v} : Set (I → Option α))) = 0 := by
        have hz : ∀ᵐ f ∂μ, ¬ project (restrictPath s f) = v := by
          filter_upwards [hlive] with f hf hv'
          exact hf i.val.val i.val.property.1 ((congrFun hv' i).trans hi)
        have he : ((project ∘ restrictPath s) ⁻¹' ({v} : Set (I → Option α))) =
            {f : Segment α | project (restrictPath s f) = v} := by
          ext f
          simp
        rw [he]
        simpa only [not_not] using ae_iff.mp hz
      have hl : μ {f | restrictPath s f ∈ project ⁻¹' {v} ∧ PathSpace.eval s f = some z ∧
          PathSpace.eval ((s : ℝ)+t) f = some b} = 0 := measure_mono_null (fun _ h => h.1) hnull
      have hr : μ {f | restrictPath s f ∈ project ⁻¹' {v} ∧ PathSpace.eval s f = some z} = 0 :=
        measure_mono_null (fun _ h => h.1) hnull
      rw [hl, hr, zero_mul]
    · push Not at hnone
      let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
      let times : Fin I.card → ℝ≥0 := fun i => ⟨(e i).val.val, (e i).val.property.1⟩
      let states : Fin I.card → α := fun i => (v (e i)).getD a
      have hstate (i : Fin I.card) : some (states i) = v (e i) := by
        unfold states
        cases hv : v (e i) with
        | none => exact (hnone (e i) hv).elim
        | some y => rfl
      have hmono : Monotone times := fun _ _ hij => e.monotone hij
      have hbound (i : Fin I.card) : times i ≤ s := (e i).val.property.2
      have hA (f : Segment α) : restrictPath s f ∈ project ⁻¹' {v} ↔
          f ∈ DoobUnitPathChainFiniteHistory.cylinder times states := by
        change project (restrictPath s f) = v ↔ ∀ i, PathSpace.eval (times i) f = some (states i)
        constructor
        · intro he i
          rw [hstate i]
          exact congrFun he (e i)
        · intro he
          funext j
          obtain ⟨i,rfl⟩ := e.surjective j
          exact (he i).trans (hstate i)
      simp_rw [hA]
      exact live_finite_past_endpoint μ K a hn hfdd s t z b times hmono hbound states
  exact (hμ₁ hC).symm.trans ((congrArg (fun m : Measure (ClosedPast α s) => m C) heq).trans (hν hC))

end

/-- Deterministic-time conditional transition for the upward process
against arbitrary measurable events of the full closed joint past. -/
theorem upPathLaw_past_endpoint (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c) (a : UpState R n)
    (s t : ℝ≥0) (z b : UpState R n) (C : Set (ClosedPast (UpState R n) s)) (hC : MeasurableSet C) :
    upPathLaw R hA he a {f | restrictPath s f ∈ C ∧ PathSpace.eval s f = some z ∧
        PathSpace.eval ((s : ℝ)+t) f = some b} =
      upPathLaw R hA he a {f | restrictPath s f ∈ C ∧ PathSpace.eval s f = some z} *
        ENNReal.ofReal (upKernelH R h c t z b) :=
  full_past_endpoint_of_fdd (upPathLaw R hA he a) (upKernelH R h c) a
    (upKernelH_stochasticSemigroup R hA he).1 (fun _ => upPathLaw_fdd R hA he a)
    (ae_upPathLaw_live R hA he a) s t z b C hC

/-- Deterministic-time conditional transition for the same-size process
against arbitrary measurable events of the full closed joint past. -/
theorem samePathLaw_past_endpoint (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c) (a : SameState R n)
    (s t : ℝ≥0) (z b : SameState R n) (C : Set (ClosedPast (SameState R n) s)) (hC : MeasurableSet C) :
    samePathLaw R hA he a {f | restrictPath s f ∈ C ∧ PathSpace.eval s f = some z ∧
        PathSpace.eval ((s : ℝ)+t) f = some b} =
      samePathLaw R hA he a {f | restrictPath s f ∈ C ∧ PathSpace.eval s f = some z} *
        ENNReal.ofReal (sameKernelH R h c t z b) :=
  full_past_endpoint_of_fdd (samePathLaw R hA he a) (sameKernelH R h c) a
    (sameKernelH_stochasticSemigroup R hA he).1 (fun _ => samePathLaw_fdd R hA he a)
    (ae_samePathLaw_live R hA he a) s t z b C hC

#print axioms upPathLaw_past_endpoint
#print axioms samePathLaw_past_endpoint

end KM.Graphical.BlockDoobPathHistory
