module

public import InhomogeneousModels.BridgeBottomPathLimitSource
public import InhomogeneousModels.BridgeScalarProbabilitySourceIndependent

/-! The probability conclusion of Theorem 2.50 directly on the independent
walks conditioned on their packed endpoints and strip nonintersection. -/
@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.BridgeScalar

open BlockToeplitzBridge FiniteConfiguration

/-- Free-row bottom paths read from an entire finite walk history. -/
def rawFiniteBottomPaths {n m : ℕ} (k : ℕ) (p : RawHistory n m) : Fin (m+1) → Fin k → ℕ :=
  fun r i => if hi : i.val < n then p r.succ.castSucc ⟨i.val,hi⟩ else i.val

@[simp] theorem rawFiniteBottomPaths_embedHistory {n m : ℕ} (M k : ℕ) (h : History n m) :
    rawFiniteBottomPaths k (embedHistory M h) = finiteBottomPaths k h := by
  funext r i
  simp only [rawFiniteBottomPaths, finiteBottomPaths, embedHistory_free]

/-- The actual conditioned walk probabilities converge jointly for all
bottom-rank tuples, given only the analytic entry limit from Section 13.
The same limiting probability satisfies all source indexed correlations. -/
theorem source_conditioned_bottom_path_limit {a : Rates} {A B m : ℕ} {c : ℝ}
    {α : Fin A → ℝ} {β : Fin B → ℝ} {H : Finset (Fin A)}
    (hc : 0 ≤ c) (hc3 : c < 1/3) (ha : CoreBounds a c)
    (h : PolynomialBounds c α β (Fin.elim0 : Fin 0 → ℝ) H)
    (order : Fin (m+2) ≃ Fin A ⊕ Fin B)
    (Klim : Sites m → Sites m → ℂ)
    (hK : ∀ x y, Tendsto (fun N =>
      sourceKernel a sourceContour (bridgeSymbols (sourceSteps α β order)) N H.card m x y)
      atTop (𝓝 (Klim x y))) :
    ∃ (ν : (N : ℕ) → ProbabilityMeasure (RawHistory (1*N) m)) (μ : ProbabilityMeasure (Occupation m)),
      (∀ N, (ν N : Measure (RawHistory (1*N) m)) =
        ProbabilityTheory.cond (independentHistoryLaw a (sourceSteps α β order) (1*N) m)
          (bridgeEvent (sourceSteps α β order) (1*N) H.card m)) ∧
      (∀ᵐ η ∂(μ : Measure (Occupation m)), ∀ r : Fin (m+1),
        StrictMono (fun i : ℕ => readRank H.card r i η) ∧
        (∀ i, readRank H.card r i η ∈ Set.Icc i (H.card+i)) ∧
        ∀ x, η (r,x) = true ↔ ∃ i, readRank H.card r i η = x) ∧
      (∀ k : ℕ, ∀ sites : Fin k → Sites m, Function.Injective sites →
        (((μ : Measure (Occupation m))
          {η | ∀ i, ∃ j, readRank H.card (sites i).1 j η = (sites i).2}).toReal : ℂ) =
          Matrix.det (fun i j => Klim (sites i) (sites j))) ∧
      ∀ k : ℕ, Tendsto (fun N => (ν N).map (rawFiniteBottomPaths k)) atTop
        (𝓝 (μ.map (bottomPaths H.card k))) := by
  obtain ⟨ν,μ,hν,_,hinc,hrank,hpaths⟩ := source_bridge_bottom_path_limit hc hc3 ha h order Klim hK
  obtain ⟨R,_,_,_,hcond⟩ := source_bridge_law_is_conditioned hc hc3 ha h m order
  let νRaw (N : ℕ) := (ν N).map (embedHistory H.card)
  refine ⟨νRaw,μ,?_,hrank,?_,?_⟩
  · intro N
    change (ν N : Measure (History (1*N) m)).map (embedHistory H.card) = _
    rw [hν N]
    exact (hcond N).2.2.2.2
  · intro k sites hinj
    exact indexed_rank_inclusion μ H.card Klim hinc (hrank.mono fun _ hη r => (hη r).2.2) sites hinj
  · intro k
    convert hpaths k using 1
    funext N
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (rawFiniteBottomPaths k)
      (Measure.map (embedHistory H.card) (ν N : Measure (History (1*N) m))) = _
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    have he : rawFiniteBottomPaths k ∘ (embedHistory H.card : History (1*N) m → RawHistory (1*N) m) =
        finiteBottomPaths k := funext (rawFiniteBottomPaths_embedHistory H.card k)
    rw [he]
    rfl

end InhomogeneousModels.BridgeScalar
