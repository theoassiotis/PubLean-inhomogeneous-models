module

public import DetStructures.EynardMehta.TestPoints
public import DetStructures.KarlinMcGregor.MinorSemigroup
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

                                                                   
                                                                       
                                                                         
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators ENNReal
namespace KM.Reuse
open DetStructures.EynardMehta

theorem positiveTonelli {α β : Type*} (f : α → β → ℝ≥0∞) :
    (∑' a, ∑' b, f a b) = ∑' b, ∑' a, f a b :=
  ENNReal.tsum_comm

theorem uniformizedRows {α : Type*} {p : α → α → ℝ}
    (hp : ∀ a, DetStructures.CountingProbability (p a))
    (c t : ℝ) (hct : 0 ≤ c * t) (a : α) :
    DetStructures.CountingProbability (DetStructures.poissonEvolution c p t a) :=
  DetStructures.poissonEvolution_countingProbability hp c t hct a

open scoped Matrix.Norms.Operator in
theorem finiteCompoundExponential (N B : ℕ) (A : Matrix (Fin B) (Fin B) ℝ) (t : ℝ) :
    DetStructures.KM.MinorSemigroup.compound N (NormedSpace.exp (t • A)) =
      NormedSpace.exp (t • DetStructures.KM.MinorSemigroup.liftGenerator N A) :=
  DetStructures.KM.MinorSemigroup.compound_exp N B A t

theorem finiteFredholm {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (W D : Matrix β β ℝ) (U : Matrix α β ℝ) (V : Matrix β α ℝ)
    (hA : (1-W).det = 1) (hB : (1-W*(1+D)).det = 1)
    (hG : IsUnit (extendedGram W U V).det) :
    (U * (1+D) * (1-W*(1+D))⁻¹ * V).det =
      (extendedGram W U V).det * (1 + D * extendedKernel W U V).det :=
  extended_generating_determinant W D U V hA hB hG

theorem finiteInclusionCorrelations {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    [DecidableEq ι] (w : Ω → ℝ) (sites : Ω → Finset ι) (K : Matrix ι ι ℝ)
    (hgen : ∀ f : ι → ℝ,
      (∑ q, w q * ∏ i ∈ sites q, (1 + f i)) = (1 + Matrix.diagonal f * K).det) :
    ∀ s : Finset ι, inclusionMass w sites s = principalMinor K s :=
  finite_process_correlations w sites K hgen

theorem finiteVirtualCorrelations {N M : ℕ}
    (φ : ℕ → Matrix (Fin M) (Fin M) ℝ) (v : ℕ → Fin M → ℝ)
    (Ψ : Matrix (Fin M) (Fin N) ℝ)
    (hZ : (virtualBasis φ v N * Ψ).det ≠ 0) {k : ℕ}
    (z : Fin k → LevelSite N M) (hinj : Function.Injective z) :
    (∑' q : VirtualChain M N,
      if ∀ i, z i ∈ chainOccupied N q then virtualEnsemble φ v N Ψ q else 0) =
      Matrix.det (fun i j => virtualKernel φ v Ψ (z i) (z j)) :=
  virtualEnsemble_testPoints φ v Ψ hZ z hinj

#print axioms finiteVirtualCorrelations
#print axioms finiteCompoundExponential
#print axioms finiteFredholm
#print axioms finiteInclusionCorrelations
#print axioms positiveTonelli
#print axioms uniformizedRows
end KM.Reuse
