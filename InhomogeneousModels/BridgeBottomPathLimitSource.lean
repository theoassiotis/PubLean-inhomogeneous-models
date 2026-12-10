module

public import InhomogeneousModels.BridgeBottomPathLimitUnique
public import InhomogeneousModels.BridgeScalarProbabilitySourceAnalytic

/-! At the bounds of Theorem 2.50, the scalar bridge laws, the rank support,
and the probability interpretation of the limiting kernel require only the
analytic convergence of the finite kernel entries. -/
@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.BridgeScalar

open BlockToeplitzBridge FiniteConfiguration

/-- The finite-set inclusion formulas give the paper's correlation
coordinates for any injective indexing of finitely many sites. -/
theorem indexed_inclusion_of_inclusion {m k : ℕ} (μ : ProbabilityMeasure (Occupation m))
    (K : Sites m → Sites m → ℂ)
    (hμ : ∀ S : Finset (Sites m),
      (((μ : Measure (Occupation m)) (inclusion S)).toReal : ℂ) = inclusionDet K S)
    (sites : Fin k → Sites m) (hsites : Function.Injective sites) :
    (((μ : Measure (Occupation m)) {η | ∀ i, η (sites i) = true}).toReal : ℂ) =
      Matrix.det (fun i j => K (sites i) (sites j)) := by
  let S := Finset.univ.image sites
  let f (i : Fin k) : S := ⟨sites i,Finset.mem_image_of_mem sites (Finset.mem_univ _)⟩
  let e := Equiv.ofBijective f ⟨fun _ _ he => hsites (congrArg Subtype.val he),by
    intro x
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp x.property
    exact ⟨i,Subtype.ext hi⟩⟩
  have he : {η : Occupation m | ∀ i, η (sites i) = true} = inclusion S := by
    ext η
    change (∀ i, η (sites i) = true) ↔ ∀ x ∈ S, η x = true
    constructor
    · intro h x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact h i
    · exact fun h i => h (sites i) (f i).property
  rw [he,hμ S]
  exact (Matrix.det_submatrix_equiv_self e (fun i j : S => K i.val j.val)).symm

/-- The source's indexed correlations in the language of the actual ranked
paths, under the equivalence of occupied sites with their recovered ranks. -/
theorem indexed_rank_inclusion {m k : ℕ} (μ : ProbabilityMeasure (Occupation m))
    (M : ℕ) (K : Sites m → Sites m → ℂ)
    (hμ : ∀ S : Finset (Sites m),
      (((μ : Measure (Occupation m)) (inclusion S)).toReal : ℂ) = inclusionDet K S)
    (hrank : ∀ᵐ η ∂(μ : Measure (Occupation m)), ∀ r : Fin (m+1), ∀ x,
      η (r,x) = true ↔ ∃ i, readRank M r i η = x)
    (sites : Fin k → Sites m) (hsites : Function.Injective sites) :
    (((μ : Measure (Occupation m))
      {η | ∀ i, ∃ j, readRank M (sites i).1 j η = (sites i).2}).toReal : ℂ) =
      Matrix.det (fun i j => K (sites i) (sites j)) := by
  have he : {η | ∀ i, ∃ j, readRank M (sites i).1 j η = (sites i).2}
      =ᵐ[(μ : Measure (Occupation m))] {η | ∀ i, η (sites i) = true} := by
    filter_upwards [hrank] with η hη
    exact propext (forall_congr' fun i => (hη (sites i).1 (sites i).2).symm)
  rw [measure_congr he]
  exact indexed_inclusion_of_inclusion μ K hμ sites hsites

/-- The probability conclusion of Theorem 2.50 at its exact scalar parameter
bounds, conditional only on the analytic convergence of the (141) kernel to
`Klim`. All finite laws are the actual (129) bridges on the source contour,
with (M) determined by the selected high Bernoulli factors. -/
theorem source_bridge_bottom_path_limit {a : Rates} {A B m : ℕ} {c : ℝ}
    {α : Fin A → ℝ} {β : Fin B → ℝ} {H : Finset (Fin A)}
    (hc : 0 ≤ c) (hc3 : c < 1/3) (ha : CoreBounds a c)
    (h : PolynomialBounds c α β (Fin.elim0 : Fin 0 → ℝ) H)
    (order : Fin (m+2) ≃ Fin A ⊕ Fin B)
    (Klim : Sites m → Sites m → ℂ)
    (hK : ∀ x y, Tendsto (fun N =>
      sourceKernel a sourceContour (bridgeSymbols (sourceSteps α β order)) N H.card m x y)
      atTop (𝓝 (Klim x y))) :
    ∃ (ν : (N : ℕ) → ProbabilityMeasure (History (1*N) m)) (μ : ProbabilityMeasure (Occupation m)),
      (∀ N, (ν N : Measure (History (1*N) m)) =
        law a sourceContour (bridgeSymbols (sourceSteps α β order)) N H.card m) ∧
      Tendsto (occupationLaw ν) atTop (𝓝 μ) ∧
      (∀ S : Finset (Sites m),
        (((μ : Measure (Occupation m)) (inclusion S)).toReal : ℂ) = inclusionDet Klim S) ∧
      (∀ᵐ η ∂(μ : Measure (Occupation m)), ∀ r : Fin (m+1),
        StrictMono (fun i : ℕ => readRank H.card r i η) ∧
        (∀ i, readRank H.card r i η ∈ Set.Icc i (H.card+i)) ∧
        ∀ x, η (r,x) = true ↔ ∃ i, readRank H.card r i η = x) ∧
      ∀ k : ℕ, Tendsto (fun N => (ν N).map (finiteBottomPaths k)) atTop
        (𝓝 (μ.map (bottomPaths H.card k))) := by
  obtain ⟨R,hR,hC,hf,hpos⟩ := source_bridge_probability_circle hc hc3 ha h m order
  let ν := bridgeProbability hR hC hf (fun N => (hpos N).1)
  obtain ⟨μ,hlim,hinc,hrank,hpaths⟩ := bridge_bottom_path_limit hR hC hf (fun N => (hpos N).1) Klim hK
  exact ⟨ν,μ,fun _ => rfl,hlim,hinc,hrank,hpaths⟩

end InhomogeneousModels.BridgeScalar
