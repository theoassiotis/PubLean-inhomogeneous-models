module

public import InhomogeneousModels.RowHarmonic
public import InhomogeneousModels.MixedPackedGibbs

/-! The normalization and adjacent-level coherence in arXiv:2310.18055v2,
Propositions 10.1–10.2. The family is the actual packed-row h kernel in
(23). Positivity is isolated from the analytic harmonicity and intertwining:
it will be supplied by limits of the finite mixed probabilistic models. -/

@[expose] public section

open Set Filter
open scoped BigOperators Topology NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels
namespace GraphDuality

/-- Level `n` in this family has `n+1` particles (the source starts at one). -/
abbrev RowFamily := (n : ℕ) → W (n + 1) → ℝ

/-- Probability normalization and the exact adjacent-row pushforward (20). -/
def Coherent (a : Rates) (μ : RowFamily) : Prop :=
  (∀ n, DetStructures.CountingProbability (μ n)) ∧
    ∀ (n : ℕ) (x : W (n + 1)),
      (∑' y : W (n + 2), μ (n + 1) y * rowLink a y x) = μ n x

/-- Equation (23), with the real-valued measure convention explicit. -/
def symbolFamily (a : Rates) (C : Contour) (f : ℂ → ℂ) : RowFamily :=
  fun n y => (rowHKernel a C f (packedRow (n + 1)) y).re

/-- The unique row below a fully packed row is fully packed. -/
theorem rowLink_packed (a : Rates) (n : ℕ) (x : W n) :
    rowLink a (packedRow (n + 1)) x = delta (packedRow n) x := by
  have hzero (z : W n) (hz : z ≠ packedRow n) :
      rowLink a (packedRow (n + 1)) z = 0 := by
    have hn : ¬ Interlaces z.val (packedRow (n + 1)).val := by
      intro h
      apply hz
      apply Subtype.ext
      funext i
      have hi := h i
      change i.val ≤ z.val i ∧ z.val i < i.val + 1 at hi
      change z.val i = i.val
      omega
    simp [rowLink, weightedLink, hn]
  by_cases hx : x = packedRow n
  · subst x
    have h := (rowLink_hasSum_one a (packedRow (n + 1))).tsum_eq
    rw [tsum_eq_single (packedRow n) (fun z hz => hzero z hz)] at h
    simpa [delta] using h
  · simp [delta, Ne.symm hx, hzero x hx]

theorem rowLink_le_one (a : Rates) {n : ℕ} (y : W (n + 1)) (x : W n) :
    rowLink a y x ≤ 1 := by
  have h := (rowLink_hasSum_one a y).summable
  calc
    rowLink a y x ≤ ∑' z, rowLink a y z := h.le_tsum x (fun z _ => rowLink_nonneg a y z)
    _ = 1 := (rowLink_hasSum_one a y).tsum_eq

/-- Harmonicity gives total mass one without a tightness assumption on
the finite symbol approximations (Proposition 10.2). -/
theorem symbolFamily_hasSum_one {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (hfzero : f 0 = 1) (n : ℕ) :
    HasSum (symbolFamily a C f n) 1 := by
  change HasSum (fun y : W (n + 1) => (rowHKernel a C f (packedRow (n + 1)) y).re) 1
  simpa only [Complex.reCLM_apply, Complex.one_re] using
    Complex.reCLM.hasSum (rowHKernel_hasSum_one hR hC hf hfzero (packedRow (n + 1)))

/-- The source intertwining (58), applied to the packed initial row,
is exactly the graph-coherence pushforward. -/
theorem symbolFamily_pushforward {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (hfzero : f 0 = 1)
    (n : ℕ) (x : W (n + 1)) :
    (∑' y : W (n + 2), symbolFamily a C f (n + 1) y * rowLink a y x) =
      symbolFamily a C f n x := by
  have hs := (rowHKernel_hasSum_one hR hC hf hfzero (packedRow (n + 2))).summable
  have habs : Summable (fun y : W (n + 2) =>
      rowHKernel a C f (packedRow (n + 2)) y * (rowLink a y x : ℂ)) := by
    apply Summable.of_norm_bounded hs.norm
    intro y
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rowLink_nonneg a y x)]
    exact mul_le_of_le_one_right (norm_nonneg _) (rowLink_le_one a y x)
  have h := theorem411 hR hC hf hfzero (packedRow (n + 2)) x
  simp_rw [rowLink_packed] at h
  rw [tsum_eq_single (packedRow (n + 1))] at h
  · have hr := congrArg Complex.re h
    rw [Complex.re_tsum habs] at hr
    simpa only [symbolFamily, delta, ite_true, Complex.ofReal_one, one_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using hr
  · intro z hz
    simp [delta, Ne.symm hz]

/-- The only probabilistic input still needed after analytic normalization
and source intertwining is positivity of the actual packed h kernel. -/
theorem coherent_symbolFamily_of_nonneg {a : Rates} {R : ℝ} {C : Contour}
    (hR : 0 < R) (hC : RateContour a R C) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (halfPlane R)) (hfzero : f 0 = 1)
    (hpos : ∀ n y, 0 ≤ symbolFamily a C f n y) :
    Coherent a (symbolFamily a C f) := by
  refine ⟨fun n => ?_, symbolFamily_pushforward hR hC hf hfzero⟩
  have hs := symbolFamily_hasSum_one hR hC hf hfzero n
  exact ⟨hpos n, hs.summable, hs.tsum_eq⟩

/-- Positivity and reality pass from the finite probabilistic symbols to
the actual symbol, using only pointwise convergence of the packed kernels.
Normalization is deliberately supplied separately by harmonicity above. -/
theorem symbolFamily_limit_properties {a : Rates} {C : Contour}
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ k n, Stochastic (rowTransition a C (F k) (N := n)))
    (hlim : ∀ (n : ℕ) (y : W (n + 1)),
      Tendsto (fun k => rowHKernel a C (F k) (packedRow (n + 1)) y) atTop
        (𝓝 (rowHKernel a C f (packedRow (n + 1)) y))) :
    (∀ n y, (symbolFamily a C f n y : ℂ) = rowHKernel a C f (packedRow (n + 1)) y) ∧
      ∀ n y, 0 ≤ symbolFamily a C f n y := by
  have hreal (k n : ℕ) (y : W (n + 1)) :
      ((rowHKernel a C (F k) (packedRow (n + 1)) y).re : ℂ) =
        rowHKernel a C (F k) (packedRow (n + 1)) y := by
    simpa only [rowTransition_eq_rowHKernel] using
      (((hF k (n + 1)) (packedRow (n + 1))).1 y).1.symm
  have hpos (k n : ℕ) (y : W (n + 1)) :
      0 ≤ (rowHKernel a C (F k) (packedRow (n + 1)) y).re := by
    simpa only [rowTransition_eq_rowHKernel] using
      (((hF k (n + 1)) (packedRow (n + 1))).1 y).2
  constructor
  · intro n y
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Complex.continuous_re.continuousAt.tendsto.comp (hlim n y))
    exact tendsto_nhds_unique (hc.congr' (Eventually.of_forall (fun k => hreal k n y))) (hlim n y)
  · intro n y
    exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (hlim n y))
      (Eventually.of_forall (fun k => hpos k n y))

end GraphDuality
end InhomogeneousModels
