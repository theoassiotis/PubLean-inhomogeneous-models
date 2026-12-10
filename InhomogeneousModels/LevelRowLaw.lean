module

public import InhomogeneousModels.LevelRowKernelSemigroup
public import InhomogeneousModels.LevelGibbsEvolution
public import InhomogeneousModels.ContinuousTopProcess

/-! The probabilistic conclusion of Theorem 2.24, with an explicit
finite-observation statement on the original packed array process. -/
@[expose] public section

open MeasureTheory Set
open scoped NNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels

/-- The normalized row semigroup and all finite-dimensional laws at the
designated level. The local time (t-s) is passed to the scalar symbol. -/
def LevelRowConclusions {τ : Type*} [Zero τ] [LinearOrder τ]
    (kind : LevelTiltKind) (a : Rates) (γ : ℕ → ℝ)
    (lag : τ → τ → kind.Time) (C : Contour) (μ : Measure (τ → InfiniteArray)) : Prop :=
  ∀ n : ℕ,
    (∀ t, Stochastic (levelRowKernel a C kind t (fun i : Fin (n + 1) => γ i.val))) ∧
    (∀ (m : ℕ) (times : Fin (m + 1) → τ) (states : Fin (m + 1) → W (n + 1)),
      StrictMono times → 0 ≤ times 0 →
      ((μ {ω | ∀ i, topRow ((ω (times i)).truncate (n + 1)) = states i}).toReal : ℂ) =
        finiteHistoryWeight (fun s t =>
          levelRowKernel a C kind (lag s t) (fun i => γ i.val)) (packedRow (n + 1)) times states)

/-- All the products describing the row law are symmetric in the first
(n) parameters, including repeated parameters. -/
theorem levelFiniteHistoryWeight_permute {τ : Type*} [Zero τ]
    (kind : LevelTiltKind) (a : Rates) (C : Contour) (lag : τ → τ → kind.Time)
    {n m : ℕ} (γ : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (times : Fin (m + 1) → τ) (states : Fin (m + 1) → W n) :
    finiteHistoryWeight (fun s t => levelRowKernel a C kind (lag s t) (γ ∘ σ))
        (packedRow n) times states =
      finiteHistoryWeight (fun s t => levelRowKernel a C kind (lag s t) γ)
        (packedRow n) times states := by
  simp only [finiteHistoryWeight, levelRowKernel_permute]

/-- Extract the observed row history on an actual packed array measure from
the corresponding reindexed table of finite-depth array histories. -/
theorem levelRowHistory_of_arrayHistory {τ : Type*} [Zero τ] [LinearOrder τ]
    {μ : Measure (τ → InfiniteArray)}
    {K : (N : ℕ) → τ → τ → Array N → Array N → ℝ} (hμ : PackedArrayPathLaw K μ)
    {n m : ℕ} (times : Fin (m + 1) → τ) (htimes : StrictMono times) (hzero : 0 ≤ times 0)
    (states : Fin (m + 1) → W (n + 1)) :
    (μ {ω | ∀ i, topRow ((ω (times i)).truncate (n + 1)) = states i}).toReal =
      ∑' b : Fin (m + 1) → Array (n + 1), if (fun i => topRow (b i)) = states then
        finiteHistoryWeight (K (n + 1)) (packed (n + 1)) times b else 0 := by
  let hprob : IsProbabilityMeasure μ := hμ.1
  let b (ω : τ → InfiniteArray) (i : Fin (m + 1)) := (ω (times i)).truncate (n + 1)
  let S : Set (Fin (m + 1) → Array (n + 1)) := {x | (fun i => topRow (x i)) = states}
  have hb : Measurable b := Measurable.of_eval (fun i =>
    (measurable_truncate (n + 1)).comp (measurable_pi_apply (times i)))
  have hev : {ω : τ → InfiniteArray | ∀ i, topRow ((ω (times i)).truncate (n + 1)) = states i} =
      b ⁻¹' S := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, S, b, funext_iff]
  have hc (x : Fin (m + 1) → Array (n + 1)) :
      (μ (b ⁻¹' {x})).toReal = finiteHistoryWeight (K (n + 1)) (packed (n + 1)) times x := by
    have hs : b ⁻¹' {x} =
        {ω : τ → InfiniteArray | ∀ i, (ω (times i)).truncate (n + 1) = x i} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, funext_iff, b]
    rw [hs]
    exact hμ.2 (n + 1) m times x htimes hzero
  rw [hev, real_measure_preimage_eq_tsum μ hb S]
  simp only [hc, S, mem_ofPred_eq]

/-- Convert an identified real probability row to the contour formulation. -/
theorem stochastic_of_countingProbability {α : Type*} {Q : α → α → ℝ} {P : α → α → ℂ}
    (hQ : ∀ x, DetStructures.CountingProbability (Q x))
    (hP : ∀ x y, (Q x y : ℂ) = P x y) : Stochastic P := by
  intro x
  have hs : HasSum (Q x) 1 := (hQ x).2.1.hasSum_iff.mpr (hQ x).2.2
  refine ⟨fun y => ?_, ?_⟩
  · rw [← hP, Complex.ofReal_re]
    exact ⟨rfl, (hQ x).1 y⟩
  · simpa only [← hP, Complex.ofReal_re] using hs

end InhomogeneousModels
