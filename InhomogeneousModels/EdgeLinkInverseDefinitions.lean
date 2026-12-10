module

public import InhomogeneousModels.Edges

/-! The forward determinant hats in (107)/(108), arXiv:2310.18055v2.
Their interpretation as actual edge-fibre masses is Proposition9.2 and
is deliberately separate from the determinant contractions of Proposition9.4. -/
@[expose] public section
noncomputable section
namespace InhomogeneousModels

/-- Equation (107): strict top row to strict right edge. -/
def forwardRightHat (a : Rates) {N : ℕ} (v y : W (N+1)) : ℂ :=
  Matrix.det (fun i j : Fin (N+1) =>
    kernelPower (psiRight a) (N-j.val) (v.val i) (y.val j))

/-- Equation (108): strict top row to the weak left edge. -/
def forwardLeftHat (a : Rates) {N : ℕ} (v : W (N+1)) (y : WeakW (N+1)) : ℂ :=
  Matrix.det (fun i j : Fin (N+1) =>
    kernelPower (psiLeft a) j.val (v.val i) (y.val j))

end InhomogeneousModels
