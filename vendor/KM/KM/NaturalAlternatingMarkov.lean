module

public import KM.NaturalAlternatingMarkovFiniteHistory

/-! Deterministic-time Markov conditioning for the actual finite-depth
natural alternating path. The entire closed past carries its evaluation
sigma algebra. Finite-dimensional multiplication is first checked on
every cylinder, then the equality of finite measures gives the result
for arbitrary measurable events of the complete past. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.NaturalAlternatingMarkov
open NaturalAlternatingHorizon (LiveState globalLaw evaluateHorizon evaluateHorizon_measurable
  cylinder pushBlockMass_ne_top)

abbrev Past (d : ℕ) (s : ℝ≥0) := Icc (0 : ℝ) (s : ℝ) → State d

private theorem finite_past_endpoint (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {d m : ℕ} (x : LiveState d) (s t : ℝ≥0) (z b : State d)
    (times : Fin m → ℝ≥0) (hmono : Monotone times) (hbound : ∀ j, times j ≤ s)
    (states : Fin m → State d) :
    globalLaw R hR hL hN x
        {f | f ∈ cylinder times states ∧ PathSpace.eval s f = z ∧
          PathSpace.eval ((s : ℝ)+t) f = b} =
      globalLaw R hR hL hN x
        {f | f ∈ cylinder times states ∧ PathSpace.eval s f = z} *
          pushBlockMass R t z b := by
  have h := globalLaw_snoc R hR hL hN x (Fin.snoc times s)
    (monotone_snoc times s hmono hbound) (Fin.snoc states z) (s+t) b
    (by rw [Fin.snoc_last]; exact le_add_of_nonneg_right (zero_le : 0 ≤ t))
  simpa only [cylinder_snoc, mem_ofPred_eq, and_assoc, NNReal.coe_add,
    Fin.snoc_last, add_sub_cancel_left] using h

/-- Conditional transition at a deterministic cut, tested against an
arbitrary measurable event of the whole closed past and a present state. -/
theorem full_past_endpoint (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {d : ℕ} (x : LiveState d) (s t : ℝ≥0) (z b : State d)
    (C : Set (Past d s)) (hC : MeasurableSet C) :
    globalLaw R hR hL hN x
        {f | evaluateHorizon s f ∈ C ∧ PathSpace.eval s f = z ∧
          PathSpace.eval ((s : ℝ)+t) f = b} =
      globalLaw R hR hL hN x
        {f | evaluateHorizon s f ∈ C ∧ PathSpace.eval s f = z} * pushBlockMass R t z b := by
  classical
  let law := globalLaw R hR hL hN x
  let P : Set (PathSpace.Space (State d)) := {f | PathSpace.eval s f = z}
  let F : Set (PathSpace.Space (State d)) := {f | PathSpace.eval ((s : ℝ)+t) f = b}
  let μ := (law.restrict (P ∩ F)).map (evaluateHorizon s)
  let ν₀ := (law.restrict P).map (evaluateHorizon s)
  let ν := pushBlockMass R t z b • ν₀
  have hm₀ : Measurable (evaluateHorizon (d := d) s) := evaluateHorizon_measurable s
  have hμ_apply {A : Set (Past d s)} (hA : MeasurableSet A) :
      μ A = law {f | evaluateHorizon s f ∈ A ∧ PathSpace.eval s f = z ∧
        PathSpace.eval ((s : ℝ)+t) f = b} := by
    rw [Measure.map_apply hm₀ hA, Measure.restrict_apply (hA.preimage hm₀)]
    rfl
  have hν_apply {A : Set (Past d s)} (hA : MeasurableSet A) :
      ν A = law {f | evaluateHorizon s f ∈ A ∧ PathSpace.eval s f = z} *
        pushBlockMass R t z b := by
    rw [Measure.smul_apply, Measure.map_apply hm₀ hA, Measure.restrict_apply (hA.preimage hm₀),
      smul_eq_mul, mul_comm]
    rfl
  have hν₀ : IsFiniteMeasure ν₀ := by
    dsimp only [ν₀, law]
    infer_instance
  have hν : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top
      ((pushBlockMass_ne_top R hR hL t z b).lt_top) (measure_lt_top ν₀ _)
  have heq : μ = ν := by
    apply IsProjectiveLimit.unique (P := fun I : Finset (Icc (0 : ℝ) (s : ℝ)) => ν.map I.restrict)
      ?_ (fun _ => rfl)
    intro I
    apply Measure.ext_of_singleton
    intro v
    let project : Past d s → (I → State d) := I.restrict
    have hm : Measurable project := Finset.measurable_restrict I
    have hV : MeasurableSet ({v} : Set (I → State d)) := measurableSet_singleton v
    change μ.map project {v} = ν.map project {v}
    rw [Measure.map_apply hm hV, Measure.map_apply hm hV,
      hμ_apply (hm hV), hν_apply (hm hV)]
    let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
    let times : Fin I.card → ℝ≥0 := fun j => ⟨(e j).val.val, (e j).val.property.1⟩
    have hmono : Monotone times := fun _ _ hij => e.monotone hij
    have hbound (j : Fin I.card) : times j ≤ s := (e j).val.property.2
    have hA (f : PathSpace.Space (State d)) :
        evaluateHorizon s f ∈ project ⁻¹' {v} ↔
          f ∈ cylinder times (v ∘ e) := by
      change project (evaluateHorizon s f) = v ↔
        (fun j => PathSpace.eval (times j) f) = v ∘ e
      constructor
      · intro hv
        funext j
        exact congrFun hv (e j)
      · intro hv
        funext j
        obtain ⟨i,rfl⟩ := e.surjective j
        exact congrFun hv i
    simp_rw [hA]
    exact finite_past_endpoint R hR hL hN x s t z b times hmono hbound (v ∘ e)
  exact (hμ_apply hC).symm.trans ((congrArg (fun m : Measure (Past d s) => m C) heq).trans
    (hν_apply hC))

#print axioms full_past_endpoint

end KM.NaturalAlternatingMarkov
