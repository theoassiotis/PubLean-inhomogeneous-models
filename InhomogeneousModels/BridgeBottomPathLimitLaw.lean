module

public import InhomogeneousModels.BridgeBottomPathLimit
public import InhomogeneousModels.BlockToeplitzBridgeKernelCorrelation

/-! The exact probability-law adapter for the scalar bridge bottom-path
limit. (129) supplies the law, the finite Eynard–Mehta determinant supplies
its cylinder probabilities, and the ordered support supplies the rank
bounds. The only further analytic input is convergence of kernel entries. -/
@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.BridgeScalar

open BlockToeplitz BlockToeplitzBridge FiniteConfiguration

/-- The scalar probability law of (129), with its exact witness of positivity. -/
def bridgeProbability {a : Rates} {R : ℝ} {C : Contour} (hR : a.spread < R)
    (hC : RateContour a R C) {f : ℕ → Symbol 1} {M m : ℕ}
    (hf : HolomorphicPrefix R f (m+1)) (hp : ∀ N, Positivity a C f N M m)
    (N : ℕ) : ProbabilityMeasure (History (1*N) m) :=
  ⟨law a C f N M m, law_probability hR hC N M m hf (hp N)⟩

private theorem law_singleton_eq_zero_of_weight_eq_zero {a : Rates} {C : Contour}
    {f : ℕ → Symbol 1} {N M m : ℕ} {h : History (1*N) m} (hw : weight a C f N M m h = 0) :
    law a C f N M m {h} = 0 := by
  simp [law_singleton, mass, hw]

/-- The rank window bound is automatic on the support of the normalized
bridge law, for all free rows and all ranks of each finite history. -/
theorem bridgeProbability_ae_rank_bound {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) {f : ℕ → Symbol 1} {M m : ℕ}
    (hf : HolomorphicPrefix R f (m+1)) (hp : ∀ N, Positivity a C f N M m) (N : ℕ) :
    ∀ᵐ h ∂(bridgeProbability hR hC hf hp N : Measure (History (1*N) m)),
      ∀ r : Fin (m+1), ∀ i : Fin (1*N), (h r).val i ≤ M+i.val := by
  rw [ae_iff]
  let E : Set (History (1*N) m) := {h | ¬∀ r : Fin (m+1), ∀ i : Fin (1*N), (h r).val i ≤ M+i.val}
  change law a C f N M m E = 0
  rw [← Measure.tsum_indicator_apply_singleton _ E (Set.to_countable E).measurableSet]
  refine (tsum_congr fun h => ?_).trans tsum_zero
  by_cases hE : h ∈ E
  · rw [Set.indicator_of_mem hE]
    apply law_singleton_eq_zero_of_weight_eq_zero
    by_contra hn
    exact hE (fun r i => (rankBounds_of_weight_ne_zero hC hf h hn r i).2)
  · exact Set.indicator_of_notMem hE _

/-- The arbitrary finite-set form of the checked Eynard–Mehta probability
formula (141), under the literal occupation map of the bridge histories. -/
theorem bridgeProbability_correlations {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) {f : ℕ → Symbol 1} {M m : ℕ}
    (hf : HolomorphicPrefix R f (m+1)) (hp : ∀ N, Positivity a C f N M m) (N : ℕ)
    (S : Finset (Sites m)) :
    (((occupationLaw (bridgeProbability hR hC hf hp) N : Measure (Occupation m)) (inclusion S)).toReal : ℂ) =
      inclusionDet (sourceKernel a C f N M m) S := by
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let sites : Fin (Fintype.card S) → Sites m := fun i => (e i).val
  have hsites : Function.Injective sites := Subtype.val_injective.comp e.injective
  have he : (occupation : History (1*N) m → Occupation m) ⁻¹' inclusion S = occupationEvent sites := by
    ext h
    change (∀ x ∈ S, occupation h x = true) ↔ ∀ i, ∃ j, (h (sites i).1).val j = (sites i).2
    simp only [occupation, decide_eq_true_eq, sites]
    constructor
    · exact fun h i => h (e i).val (e i).property
    · intro h x hx
      obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
      simpa only [hi] using h i
  rw [occupationLaw, ProbabilityMeasure.map_apply' _ measurable_occupation.aemeasurable
    (inclusion_isClopen S).isClosed.measurableSet,he]
  change ((law a C f N M m (occupationEvent sites)).toReal : ℂ) = _
  rw [source_correlations hR hC N M m hf (hp N) sites hsites]
  exact Matrix.det_submatrix_equiv_self e
    (fun i j : S => sourceKernel a C f N M m i.val j.val)

/-- Scalar (129) bridges have the exact bottom-path limit of Theorem 2.50
whenever their finite kernel converges entrywise to the stated limit kernel. -/
theorem bridge_bottom_path_limit {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread < R) (hC : RateContour a R C) {f : ℕ → Symbol 1} {M m : ℕ}
    (hf : HolomorphicPrefix R f (m+1)) (hp : ∀ N, Positivity a C f N M m)
    (Klim : Sites m → Sites m → ℂ)
    (hK : ∀ x y, Tendsto (fun N => sourceKernel a C f N M m x y) atTop (𝓝 (Klim x y))) :
    ∃ μ : ProbabilityMeasure (Occupation m),
      Tendsto (occupationLaw (bridgeProbability hR hC hf hp)) atTop (𝓝 μ) ∧
      (∀ S : Finset (Sites m),
        (((μ : Measure (Occupation m)) (inclusion S)).toReal : ℂ) = inclusionDet Klim S) ∧
      (∀ᵐ η ∂(μ : Measure (Occupation m)), ∀ r : Fin (m+1),
        StrictMono (fun i : ℕ => readRank M r i η) ∧
        (∀ i, readRank M r i η ∈ Set.Icc i (M+i)) ∧
        ∀ x, η (r,x) = true ↔ ∃ i, readRank M r i η = x) ∧
      ∀ k : ℕ, Tendsto (fun N => (bridgeProbability hR hC hf hp N).map (finiteBottomPaths k)) atTop
        (𝓝 (μ.map (bottomPaths M k))) :=
  bottom_path_limit_of_kernel (bridgeProbability hR hC hf hp)
    (bridgeProbability_ae_rank_bound hR hC hf hp) (fun N => sourceKernel a C f N M m)
    Klim (fun S => Filter.Eventually.of_forall (fun N => bridgeProbability_correlations hR hC hf hp N S)) hK

end InhomogeneousModels.BridgeScalar
