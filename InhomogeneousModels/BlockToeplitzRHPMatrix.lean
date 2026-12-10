module

public import InhomogeneousModels.BlockToeplitzRHPWeightAnalytic
public import InhomogeneousModels.BlockToeplitzRHPLower

/-! The actual finite source Riemann–Hilbert matrix. Its right blocks are
the Cauchy transforms of P𝓜 and Q𝓜, in that order. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Topology
namespace InhomogeneousModels.BlockToeplitzRHP

open BlockToeplitzPolynomial

abbrev BlockIndices (d : ℕ) := Fin d ⊕ Fin d
abbrev BlockMatrix (d : ℕ) := Matrix (BlockIndices d) (BlockIndices d) ℂ

/-- The matrix (Y) in the proof of Theorem 13.4. -/
def solutionMatrix {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ) (z : ℂ) : BlockMatrix d :=
  let P := monicPolynomial a C f N M m
  let Q := lowerPolynomial a C f N M m
  Matrix.fromBlocks (evaluate P z) (weightCauchy a C f N M m P z)
    (evaluate Q z) (weightCauchy a C f N M m Q z)

/-- The divided-quotient continuation of (Y) from the inside. -/
def insideMatrix {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ) (z : ℂ) : BlockMatrix d :=
  let P := monicPolynomial a C f N M m
  let Q := lowerPolynomial a C f N M m
  Matrix.fromBlocks (evaluate P z) (weightInside a f N M m P z)
    (evaluate Q z) (weightInside a f N M m Q z)

/-- The rational continuation of (Y) from the outside. -/
def outsideMatrix {d : ℕ} [NeZero d] (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ) (z : ℂ) : BlockMatrix d :=
  let P := monicPolynomial a C f N M m
  let Q := lowerPolynomial a C f N M m
  Matrix.fromBlocks (evaluate P z) (weightOutside a f N M m P z)
    (evaluate Q z) (weightOutside a f N M m Q z)

def jumpMatrix {d : ℕ} (a : Rates) (f : ℕ → BlockToeplitz.Symbol d)
    (N M m : ℕ) (z : ℂ) : BlockMatrix d :=
  Matrix.fromBlocks 1 (matrixWeight a f N M m z) 0 1

theorem solutionMatrix_eq_inside {a : Rates} {R : ℝ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hC : RateContour a R (circleContour c r hr))
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1)) {z : ℂ} (hz : z∈ball c r) :
    solutionMatrix a (circleContour c r hr) f N M m z =
      insideMatrix a (circleContour c r hr) f N M m z := by
  simp only [solutionMatrix,insideMatrix,weightCauchy_eq_inside hr hC N M m hf _ hz]

theorem solutionMatrix_eq_outside {a : Rates} {R : ℝ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hC : RateContour a R (circleContour c r hr))
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1)) {z : ℂ} (hz : z∈(closedBall c r)ᶜ) :
    solutionMatrix a (circleContour c r hr) f N M m z =
      outsideMatrix a (circleContour c r hr) f N M m z := by
  simp only [solutionMatrix,outsideMatrix,weightCauchy_eq_outside hr hC N M m hf _ hz]

theorem insideMatrix_differentiableOn {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d}
    (N M m : ℕ) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (i j : BlockIndices d) :
    DifferentiableOn ℂ (fun z => insideMatrix a C f N M m z i j) (halfPlane R) := by
  rcases i with i|i <;> rcases j with j|j
  · exact (monicPolynomial a C f N M m i j).differentiable.differentiableOn
  · exact weightInside_differentiableOn hC N M m hf _ i j
  · exact (lowerPolynomial a C f N M m i j).differentiable.differentiableOn
  · exact weightInside_differentiableOn hC N M m hf _ i j

theorem outsideMatrix_differentiableOn (a : Rates) (C : Contour)
    {d : ℕ} [NeZero d] (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ)
    {U : Set ℂ} (hU : ∀ z∈U,∀ b∈rateNodes a 0 (M+N),z≠b) (i j : BlockIndices d) :
    DifferentiableOn ℂ (fun z => outsideMatrix a C f N M m z i j) U := by
  rcases i with i|i <;> rcases j with j|j
  · exact (monicPolynomial a C f N M m i j).differentiable.differentiableOn
  · exact weightOutside_differentiableOn f N M m _ i j hU
  · exact (lowerPolynomial a C f N M m i j).differentiable.differentiableOn
  · exact weightOutside_differentiableOn f N M m _ i j hU

theorem solutionMatrix_differentiableOn {a : Rates} {R : ℝ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hC : RateContour a R (circleContour c r hr))
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1)) (i j : BlockIndices d) :
    DifferentiableOn ℂ (fun z => solutionMatrix a (circleContour c r hr) f N M m z i j)
      (sphere c r)ᶜ := by
  rcases i with i|i <;> rcases j with j|j
  · exact (monicPolynomial a (circleContour c r hr) f N M m i j).differentiable.differentiableOn
  · exact weightCauchy_differentiableOn hr hC N M m hf _ i j
  · exact (lowerPolynomial a (circleContour c r hr) f N M m i j).differentiable.differentiableOn
  · exact weightCauchy_differentiableOn hr hC N M m hf _ i j

theorem solutionMatrix_boundary_inside {a : Rates} {R : ℝ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hC : RateContour a R (circleContour c r hr))
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1)) (i j : BlockIndices d)
    {z : ℂ} (hz : z∈sphere c r) :
    Tendsto (fun s => solutionMatrix a (circleContour c r hr) f N M m s i j)
      (𝓝[ball c r] z) (𝓝 (insideMatrix a (circleContour c r hr) f N M m z i j)) := by
  rcases i with i|i <;> rcases j with j|j
  · exact (monicPolynomial a (circleContour c r hr) f N M m i j).continuous.continuousWithinAt
  · exact weightCauchy_boundary_inside hr hC N M m hf _ i j hz
  · exact (lowerPolynomial a (circleContour c r hr) f N M m i j).continuous.continuousWithinAt
  · exact weightCauchy_boundary_inside hr hC N M m hf _ i j hz

theorem solutionMatrix_boundary_outside {a : Rates} {R : ℝ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hC : RateContour a R (circleContour c r hr))
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1)) (i j : BlockIndices d)
    {z : ℂ} (hz : z∈sphere c r) :
    Tendsto (fun s => solutionMatrix a (circleContour c r hr) f N M m s i j)
      (𝓝[(closedBall c r)ᶜ] z) (𝓝 (outsideMatrix a (circleContour c r hr) f N M m z i j)) := by
  rcases i with i|i <;> rcases j with j|j
  · exact (monicPolynomial a (circleContour c r hr) f N M m i j).continuous.continuousWithinAt
  · exact weightCauchy_boundary_outside hr hC N M m hf _ i j hz
  · exact (lowerPolynomial a (circleContour c r hr) f N M m i j).continuous.continuousWithinAt
  · exact weightCauchy_boundary_outside hr hC N M m hf _ i j hz

/-- The source jump for the two continuations, throughout their overlap. -/
theorem matrix_extension_jump (a : Rates) (C : Contour)
    {d : ℕ} [NeZero d] (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ)
    {z : ℂ} (hz : ∀ b∈rateNodes a 0 (M+N),z≠b) :
    insideMatrix a C f N M m z = outsideMatrix a C f N M m z * jumpMatrix a f N M m z := by
  have hP := weight_extension_jump a f N M m (monicPolynomial a C f N M m) hz
  have hQ := weight_extension_jump a f N M m (lowerPolynomial a C f N M m) hz
  rw [insideMatrix,outsideMatrix,jumpMatrix,Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one,Matrix.mul_zero,add_zero]
  rw [sub_eq_iff_eq_add.mp hP,sub_eq_iff_eq_add.mp hQ]

/-- The literal (Y_+=Y_-\begin{pmatrix}I&𝓜\\0&I\end{pmatrix}) jump in the
source. The trace hypothesis excludes exactly the denominator poles. -/
theorem matrix_boundary_jump {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} [NeZero d] (f : ℕ → BlockToeplitz.Symbol d)
    (N M m : ℕ) {z : ℂ} (hz : z∈C.trace) :
    insideMatrix a C f N M m z = outsideMatrix a C f N M m z * jumpMatrix a f N M m z :=
  matrix_extension_jump a C f N M m
    (fun b hb hzb => (rateNodes_inside hC 0 (M+N) b hb).1 (hzb ▸ hz))

end InhomogeneousModels.BlockToeplitzRHP
