module

public import InhomogeneousModels.BridgeScalarProbabilitySourceConditioning

/-! Exact realization of Definition 2.49 by a product of scalar walks and
its conditioning event on the circle used in Theorem 13.7. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.BridgeScalar

open BlockToeplitzBridge

/-- Finite scalar path law for one scheduled walk from a prescribed site. -/
def singleHistoryMass (a : Rates) (steps : ℕ → DiscreteStep) (m x : ℕ) :
    (Fin (m+3) → ℕ) → ℝ :=
  DetStructures.MarkovFunctions.pathWeight (DetStructures.delta x)
    (fun j : Fin (m+2) => KilledDiscrete.mass a (steps j.val))

def singleHistoryLaw (a : Rates) (steps : ℕ → DiscreteStep) (m x : ℕ) :
    Measure (Fin (m+3) → ℕ) :=
  Measure.sum (fun p => ENNReal.ofReal (singleHistoryMass a steps m x p) • Measure.dirac p)

theorem singleHistoryMass_probability (a : Rates) (steps : ℕ → DiscreteStep) (m x : ℕ)
    (hs : ∀r≤m+1, (steps r).admissible a) :
    DetStructures.CountingProbability (singleHistoryMass a steps m x) := by
  apply DetStructures.MarkovFunctions.pathWeight_countingProbability
    (DetStructures.delta_countingProbability _)
  intro j y
  have h := hs j.val (by omega)
  have hsum := KilledDiscrete.mass_hasSum a (steps j.val) h y
  exact ⟨fun u => KilledDiscrete.mass_nonneg a (steps j.val) h y u,hsum.summable,hsum.tsum_eq⟩

theorem singleHistoryLaw_probability (a : Rates) (steps : ℕ → DiscreteStep) (m x : ℕ)
    (hs : ∀r≤m+1, (steps r).admissible a) :
    IsProbabilityMeasure (singleHistoryLaw a steps m x) := by
  have h := singleHistoryMass_probability a steps m x hs
  exact (h.2.1.hasSum_iff.mpr h.2.2).isProbabilityMeasure_sum_dirac h.1

@[simp] theorem singleHistoryLaw_singleton (a : Rates) (steps : ℕ → DiscreteStep) (m x : ℕ)
    (p : Fin (m+3) → ℕ) :
    singleHistoryLaw a steps m x {p} = ENNReal.ofReal (singleHistoryMass a steps m x p) :=
  Measure.sum_smul_dirac_singleton

private theorem delta_packed_eq_prod {n : ℕ} (p : KilledDiscrete.Config n) :
    DetStructures.delta (packedRow n).val p = ∏ i : Fin n, DetStructures.delta i.val (p i) := by
  by_cases h : (packedRow n).val = p
  · have hi (i : Fin n) : i.val = p i := congrFun h i
    simp only [DetStructures.delta,h,hi,ite_true,Finset.prod_const_one]
  · obtain ⟨i,hi⟩ : ∃ i : Fin n, i.val ≠ p i := by
      by_contra hn
      apply h
      funext i
      by_contra hv
      exact hn ⟨i,hv⟩
    unfold DetStructures.delta
    rw [ite_eq_right h]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The finite independent-transition density factors into the individual
walk densities on transposing the time and particle indices. -/
theorem independentHistoryMass_eq_prod (a : Rates) (steps : ℕ → DiscreteStep) {n m : ℕ}
    (p : RawHistory n m) : independentHistoryMass a steps n m p =
      ∏ i : Fin n, singleHistoryMass a steps m i.val (fun r => p r i) := by
  simp only [independentHistoryMass,singleHistoryMass,DetStructures.MarkovFunctions.pathWeight,
    KilledDiscrete.independentMass,Finset.prod_mul_distrib]
  rw [delta_packed_eq_prod,Finset.prod_comm]

/-- The independently scheduled finite history law is literally the product
of the individual scheduled walk laws. -/
theorem independentHistoryLaw_eq_pi (a : Rates) (steps : ℕ → DiscreteStep) (n m : ℕ)
    (hs : ∀r≤m+1, (steps r).admissible a) :
    (independentHistoryLaw a steps n m).map (fun (p : RawHistory n m) i r => p r i) =
      Measure.pi (fun i : Fin n => singleHistoryLaw a steps m i.val) := by
  let : ∀ i : Fin n, IsProbabilityMeasure (singleHistoryLaw a steps m i.val) :=
    fun i => singleHistoryLaw_probability a steps m i.val hs
  apply Measure.ext_of_singleton
  intro ps
  let p : RawHistory n m := fun r i => ps i r
  have hpre : (fun (q : RawHistory n m) i r => q r i) ⁻¹' {ps} = {p} := by
    ext q
    simp only [Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · intro he
      funext r i
      exact congrFun (congrFun he i) r
    · rintro rfl
      rfl
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton ps),hpre,
    independentHistoryLaw_singleton,Measure.pi_singleton,independentHistoryMass_eq_prod]
  simp only [singleHistoryLaw_singleton]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    (singleHistoryMass_probability a steps m i.val hs).1 (fun r => p r i))

/-- The source bridge with fixed endpoints is obtained by ordinary conditional
probability on the nonintersection and endpoint event, which is positive
under the theorem's source assumptions. The first observation is free
time one, and the terminal displacement is exactly the high-factor count. -/
theorem source_bridge_law_is_conditioned {A B : ℕ} {a : Rates} {c : ℝ}
    {α : Fin A → ℝ} {β : Fin B → ℝ} {H : Finset (Fin A)}
    (hc : 0≤c) (hc3 : c<1/3) (ha : CoreBounds a c)
    (h : PolynomialBounds c α β (Fin.elim0 : Fin 0 → ℝ) H)
    (m : ℕ) (order : Fin (m+2) ≃ Fin A ⊕ Fin B) :
    ∃ R : ℝ, a.spread<R ∧ RateContour a R sourceContour ∧
      HolomorphicPrefix R (bridgeSymbols (sourceSteps α β order)) (m+1) ∧
      ∀ N, Positivity a sourceContour (bridgeSymbols (sourceSteps α β order)) N H.card m ∧
        IsProbabilityMeasure (law a sourceContour (bridgeSymbols (sourceSteps α β order)) N H.card m) ∧
        IsProbabilityMeasure (independentHistoryLaw a (sourceSteps α β order) (1*N) m) ∧
        0 < independentHistoryLaw a (sourceSteps α β order) (1*N) m
          (bridgeEvent (sourceSteps α β order) (1*N) H.card m) ∧
        (law a sourceContour (bridgeSymbols (sourceSteps α β order)) N H.card m).map
          (embedHistory H.card) =
        ProbabilityTheory.cond (independentHistoryLaw a (sourceSteps α β order) (1*N) m)
          (bridgeEvent (sourceSteps α β order) (1*N) H.card m) := by
  obtain ⟨b,_,hb,hb3,hab,hp⟩ := exists_positive_source_bounds hc hc3 ha h
  obtain ⟨R,hR,hβR⟩ := exists_halfPlane hb hb3 hab hp
  have hC := sourceContour_rate (a.spread_nonneg.trans_lt hR) hc3 ha
  have hP := fun N => source_bridge_probability_at hb hb3 hab hp hR hβR hC m N order
  let steps := sourceSteps α β order
  have hs : ∀r≤m+1, (steps r).admissible a :=
    fun r _ => sourceSteps_admissible hb hb3 hab hp order r
  have hg : ∀r≤m+1, ∀ β, steps r = .geometric β → β*R≤1 :=
    fun r _ _ he => (sourceSteps_geometricBound hβR order r he).le
  refine ⟨R,hR,hC,(hP 0).1,fun N => ⟨(hP N).2.1,(hP N).2.2.2,?_,?_,?_⟩⟩
  · exact independentHistoryLaw_probability a steps (1*N) m hs
  · rw [bridgeEvent_probability_eq_normalizer hR hC steps N H.card m hs hg]
    exact ENNReal.ofReal_pos.mpr (hP N).2.1.partition_pos
  · exact bridge_law_map_eq_cond hR hC steps N H.card m hs hg (hP N).2.1

end InhomogeneousModels.BridgeScalar
