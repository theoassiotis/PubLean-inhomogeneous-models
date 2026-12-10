module

public import InhomogeneousModels.BridgeScalarProbabilitySource
public import InhomogeneousModels.BridgeScalarParametersAnnulus
public import InhomogeneousModels.BridgeScalarParametersEndpointCore

/-! The scalar schedule in Theorem 2.50, on the circle used by Theorem 13.7.
Bridge particles are indexed by `Fin N`. Free times are `Fin (m+1)`
representing source times 1 through L-1, with L=m+2. -/
@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.BridgeScalar

open BlockToeplitzBridge

variable {A B T : ℕ} {a : Rates} {c : ℝ} {α : Fin A → ℝ} {β : Fin B → ℝ}
    {t : Fin T → ℝ} {H : Finset (Fin A)}

/-- The positive-c source hypotheses are recovered from the strict polynomial
inequalities at any c≥0, using a nearby positive witness at zero. -/
theorem exists_positive_source_bounds (hc : 0≤c) (hc3 : c<1/3)
    (ha : CoreBounds a c) (h : PolynomialBounds c α β t H) :
    ∃ b : ℝ, c≤b ∧ 0<b ∧ b<1/3 ∧ CoreBounds a b ∧ Bounds b α β t H := by
  rcases hc.eq_or_lt with he | hp
  · subst c
    have he := (endpoint_iff_polynomial_zero α β t H).mpr h
    obtain ⟨b,hb,_,hb3,hab,hp⟩ :=
      (endpoint_core_iff_arbitrarily_small_positive a α β t H).mp ⟨ha,he⟩ 1 zero_lt_one
    exact ⟨b,hb.le,hb,hb3,hab,hp⟩
  · exact ⟨c,le_rfl,hp,hc3,ha,(bounds_iff_polynomial hp hc3 α β t H).mpr h⟩

/-- The unshifted source contour |z-1|=1. -/
def sourceContour : Contour := circleContour 1 1 zero_lt_one

theorem sourceContour_rate {R : ℝ} (hR : 0<R) (hc3 : c<1/3) (ha : CoreBounds a c) :
    RateContour a R sourceContour := by
  change RateContour a R (circleContour (↑(1 : ℝ) : ℂ) 1 zero_lt_one)
  apply circleContour_rateContour a R 1 1 zero_lt_one (by linarith)
  intro k
  rw [abs_lt]
  constructor
  · linarith [ha.1.trans (a.lower_le k)]
  · linarith [(a.le_upper k).trans ha.2]

/-- A single holomorphic half-plane and the fixed source circle work for
every particle number. Here `Fin 0` excludes pure-birth factors. -/
theorem source_bridge_probability_circle (hc : 0≤c) (hc3 : c<1/3)
    (ha : CoreBounds a c) (h : PolynomialBounds c α β (Fin.elim0 : Fin 0 → ℝ) H)
    (m : ℕ) (order : Fin (m+2) ≃ Fin A ⊕ Fin B) :
    ∃ R : ℝ, a.spread<R ∧ RateContour a R sourceContour ∧
      HolomorphicPrefix R (bridgeSymbols (sourceSteps α β order)) (m+1) ∧
      ∀ N, Positivity a sourceContour (bridgeSymbols (sourceSteps α β order)) N H.card m ∧
        IsProbabilityMeasure
          (law a sourceContour (bridgeSymbols (sourceSteps α β order)) N H.card m) := by
  obtain ⟨b,_,hb,hb3,hab,hp⟩ := exists_positive_source_bounds hc hc3 ha h
  obtain ⟨R,hR,hβR⟩ := exists_halfPlane hb hb3 hab hp
  have hC := sourceContour_rate (a.spread_nonneg.trans_lt hR) hc3 ha
  have hP := fun N => source_bridge_probability_at hb hb3 hab hp hR hβR hC m N order
  exact ⟨R,hR,hC,(hP 0).1,fun N => ⟨(hP N).2.1,(hP N).2.2.2⟩⟩

private theorem bernoulliSymbol_one_sub (a : ℝ) (z : ℂ) :
    bernoulliSymbol a (1-z) = linearFactor a z := by
  unfold bernoulliSymbol linearFactor
  ring

private theorem geometricSymbol_one_sub (a : ℝ) (z : ℂ) :
    geometricSymbol a (1-z) = geometricFactor a z := by
  unfold geometricSymbol geometricFactor
  congr 1
  ring

/-- Disjointness of the two parameter families in the schedule does not
identify repeated numerical values. Each factor occurs once. -/
theorem source_total_shiftedSymbol {L : ℕ} (order : Fin L ≃ Fin A ⊕ Fin B) (z : ℂ) :
    discreteSymbol (sourceSteps α β order) 0 L (1-z) =
      shiftedSymbol α β (Fin.elim0 : Fin 0 → ℝ) z := by
  let g : Fin A ⊕ Fin B → ℂ := Sum.elim (fun i => linearFactor (α i) z)
    (fun i => geometricFactor (β i) z)
  rw [discreteSymbol,Nat.Ico_zero_eq_range,←Fin.prod_univ_eq_prod_range]
  calc
    (∏ r : Fin L,(sourceSteps α β order r.val).symbol (1-z)) = ∏ r : Fin L,g (order r) := by
      apply Finset.prod_congr rfl
      intro r _
      rcases he : order r with i | i
      · rw [sourceSteps_bernoulli α β order r i he]
        exact bernoulliSymbol_one_sub _ _
      · rw [sourceSteps_geometric α β order r i he]
        exact geometricSymbol_one_sub _ _
    _ = shiftedSymbol α β (Fin.elim0 : Fin 0 → ℝ) z := by
      rw [order.prod_comp g,Fintype.prod_sum_type]
      simp [g,shiftedSymbol]

/-- The literal scalar Wiener-Hopf factors for Proposition 13.17, with the
chronological product from the actual Definition 2.49 schedule. -/
theorem source_total_factorization {L : ℕ} (hc : 0≤c) (hc3 : c<1/3)
    (ha : CoreBounds a c) (h : PolynomialBounds c α β (Fin.elim0 : Fin 0 → ℝ) H)
    (order : Fin L ≃ Fin A ⊕ Fin B) (z : ℂ) :
    discreteSymbol (sourceSteps α β order) 0 L (1-z) =
      plusFactor α β (Fin.elim0 : Fin 0 → ℝ) H z * minusFactor α H z := by
  obtain ⟨b,_,hb,hb3,_,hp⟩ := exists_positive_source_bounds hc hc3 ha h
  rw [source_total_shiftedSymbol]
  exact factorization α β _ H (fun i hi => (high_positive hb hb3 hp i hi).ne') z

/-- The shifted symbol and its inverse at every time are holomorphic on one
annulus. At c=0 the nearby-positive witness provides a smaller annulus. -/
theorem source_schedule_holomorphic_annulus {L : ℕ} (hc : 0≤c) (hc3 : c<1/3)
    (ha : CoreBounds a c) (h : PolynomialBounds c α β (Fin.elim0 : Fin 0 → ℝ) H)
    (order : Fin L ≃ Fin A ⊕ Fin B) :
    ∃ η : ℝ, 0<η ∧ η<1-2*c ∧ ∀ r : Fin L,
      DifferentiableOn ℂ (fun z => (sourceSteps α β order r.val).symbol (1-z)) (annulus η) ∧
      DifferentiableOn ℂ (fun z => ((sourceSteps α β order r.val).symbol (1-z))⁻¹) (annulus η) := by
  obtain ⟨b,hcb,hb,hb3,_,hp⟩ := exists_positive_source_bounds hc hc3 ha h
  obtain ⟨η,hηp,hη,hα,hβ,_⟩ := exists_model_annulus hb hb3 hp
  refine ⟨η,hηp,hη.trans_le (by linarith),?_⟩
  intro r
  rcases he : order r with i | i
  · simp only [sourceSteps_bernoulli α β order r i he, DiscreteStep.symbol,
      bernoulliSymbol_one_sub]
    exact hα i
  · simp only [sourceSteps_geometric α β order r i he, DiscreteStep.symbol,
      geometricSymbol_one_sub]
    exact hβ i

end InhomogeneousModels.BridgeScalar
