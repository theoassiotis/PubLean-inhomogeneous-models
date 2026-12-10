module

public import InhomogeneousModels.GraphDualityCoherence
public import InhomogeneousModels.GraphDualityFactorsOperators

/-! Proposition 10.2 for the actual infinite product of (21). Finite
prefixes have the mixed probabilistic row law; compact contour convergence
passes positivity and reality to the infinite symbol. Normalization and
coherence then use Proposition 4.9 and Theorem 4.11, as in the paper. -/

@[expose] public section

open Set Filter
open scoped BigOperators Topology NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels
namespace GraphParameters

variable {a : Rates}

/-- Finite parameter prefixes are the checked actual stochastic mixed
row kernels. The single analytic margin works for every prefix. -/
theorem prefix_rowTransition_stochastic (ω : GraphParameters a) {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1) (hC : RateContour a R C)
    (m n : ℕ) :
    Stochastic (rowTransition a C (ω.prefixSymbol m) (N := n)) := by
  rw [ω.prefixSymbol_eq_packedSymbol]
  apply packedSymbol_rowTransition_stochastic hR hC _ _ ω.time
  · intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    exact ω.bernoulliBound i
  · intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    exact ω.geometricBound i
  · intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    exact ((mul_le_mul_of_nonneg_right (ω.beta_le_head i)
      (a.spread_nonneg.trans_lt hR).le).trans_lt hβR).le

/-- Reality and positivity of the measures defined by the actual
infinite product in (23), with no finite-product placeholder. -/
theorem symbolFamily_properties (ω : GraphParameters a) {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1) (hC : RateContour a R C) :
    (∀ n y, (GraphDuality.symbolFamily a C ω.symbol n y : ℂ) =
      rowHKernel a C ω.symbol (packedRow (n + 1)) y) ∧
      ∀ n y, 0 ≤ GraphDuality.symbolFamily a C ω.symbol n y := by
  exact GraphDuality.symbolFamily_limit_properties
    (ω.prefix_rowTransition_stochastic hR hβR hC)
    (fun n y => ω.prefix_rowHKernel_tendsto hR hβR hC (packedRow (n + 1)) y)

/-- The real-valued family retains the full complex h-kernel formula. -/
theorem symbolFamily_cast (ω : GraphParameters a) {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1) (hC : RateContour a R C)
    (n : ℕ) (y : W (n + 1)) :
    (GraphDuality.symbolFamily a C ω.symbol n y : ℂ) =
      rowHKernel a C ω.symbol (packedRow (n + 1)) y :=
  (ω.symbolFamily_properties hR hβR hC).1 n y

theorem symbolFamily_nonneg (ω : GraphParameters a) {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1) (hC : RateContour a R C)
    (n : ℕ) (y : W (n + 1)) :
    0 ≤ GraphDuality.symbolFamily a C ω.symbol n y :=
  (ω.symbolFamily_properties hR hβR hC).2 n y

/-- Proposition 10.2: the actual infinite-factor symbol gives a coherent
sequence of probability laws for the graph's exact interlacing link. -/
theorem symbolFamily_coherent (ω : GraphParameters a) {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hβR : ω.beta 0 * R < 1) (hC : RateContour a R C) :
    GraphDuality.Coherent a (GraphDuality.symbolFamily a C ω.symbol) :=
  GraphDuality.coherent_symbolFamily_of_nonneg (a.spread_nonneg.trans_lt hR) hC
    (ω.differentiableOn_symbol hR hβR) ω.symbol_zero
    (ω.symbolFamily_nonneg hR hβR hC)

/-- An admissible common contour and a coherent family exist for every
parameter sequence in (21); the conclusion has no analytic premise. -/
theorem exists_coherent_symbolFamily (ω : GraphParameters a) :
    ∃ (R : ℝ) (C : Contour), a.spread < R ∧ ω.beta 0 * R < 1 ∧
      RateContour a R C ∧ GraphDuality.Coherent a (GraphDuality.symbolFamily a C ω.symbol) := by
  obtain ⟨R, hR, hβR⟩ := ω.exists_halfPlane
  obtain ⟨C, _, hC, _, _, _, _⟩ := exists_newtonContour_at_zero a R (a.spread_nonneg.trans_lt hR)
  exact ⟨R, C, hR, hβR, hC, ω.symbolFamily_coherent hR hβR hC⟩

end GraphParameters
end InhomogeneousModels
