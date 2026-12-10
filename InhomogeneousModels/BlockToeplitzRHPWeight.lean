module

public import InhomogeneousModels.BlockToeplitzRHPJump

/-! Exact source weight Cauchy block, with its actual finite rate poles. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped BigOperators
namespace InhomogeneousModels.BlockToeplitzRHP
open BlockToeplitzPolynomial

def poleFactor (a : Rates) (D : ℕ) : ℂ := ∏ k∈Finset.Ico 0 D,-(a.atSite k : ℂ)

def numerator {d : ℕ} {ι : Type*} (a : Rates) (f : ℕ → BlockToeplitz.Symbol d)
    (N M m : ℕ) (H : Matrix ι (Fin d) (Polynomial ℂ)) (i : ι) (j : Fin d) (z : ℂ) : ℂ :=
  poleFactor a (M+N)*∑ l,(H i l).eval z*BlockToeplitzBridge.symbolPrefix f (m+1) z l j

/-- The right-hand source block is the literal Cauchy transform of H𝓜. -/
def weightCauchy {d : ℕ} {ι : Type*} (a : Rates) (C : Contour)
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ)
    (H : Matrix ι (Fin d) (Polynomial ℂ)) (z : ℂ) : Matrix ι (Fin d) ℂ :=
  Matrix.of (fun i j => cauchy C (fun s => (evaluate H s*matrixWeight a f N M m s) i j) z)

theorem p_inv_eq_poleFactor (a : Rates) (D : ℕ) (z : ℂ) :
    (p a D z)⁻¹=poleFactor a D*inverseProduct (rateNodes a 0 D) z := by
  rw [p,← Finset.prod_inv_distrib,poleFactor,inverseProduct_rateNodes,
    ← Finset.prod_mul_distrib,Nat.Ico_zero_eq_range]
  exact Finset.prod_congr rfl (fun k _ => inv_rateFactor a k z)

/-- The source Cauchy integrand is the checked finite-pole numerator
times the literal inverse product of the rate factors. -/
theorem source_integrand_eq (a : Rates) {d : ℕ} {ι : Type*}
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ)
    (H : Matrix ι (Fin d) (Polynomial ℂ)) (i : ι) (j : Fin d) (z : ℂ) :
    (evaluate H z*matrixWeight a f N M m z) i j=
      numerator a f N M m H i j z*inverseProduct (rateNodes a 0 (M+N)) z := by
  simp only [Matrix.mul_apply,evaluate,matrixWeight,Matrix.of_apply,div_eq_mul_inv]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul,p_inv_eq_poleFactor]
  unfold numerator
  ring

theorem weightCauchy_eq (a : Rates) (C : Contour)
    {d : ℕ} {ι : Type*} (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ)
    (H : Matrix ι (Fin d) (Polynomial ℂ)) (i : ι) (j : Fin d) (z : ℂ) :
    weightCauchy a C f N M m H z i j=
      cauchy C (fun s => numerator a f N M m H i j s*inverseProduct (rateNodes a 0 (M+N)) s) z := by
  apply C.integral_congr
  intro s _
  change (evaluate H s*matrixWeight a f N M m s) i j*(s-z)⁻¹=_
  rw [source_integrand_eq a f N M m H i j s]

theorem numerator_differentiableOn {d : ℕ} {ι : Type*} (a : Rates) {R : ℝ}
    {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (H : Matrix ι (Fin d) (Polynomial ℂ)) (i : ι) (j : Fin d) :
    DifferentiableOn ℂ (numerator a f N M m H i j) (halfPlane R) := by
  apply DifferentiableOn.const_mul
  apply DifferentiableOn.fun_sum
  intro l _
  exact (H i l).differentiable.differentiableOn.mul (BlockToeplitzBridge.holomorphic_symbolPrefix hf l j)

/-- The two source Cauchy boundary values, defined by checked finite division. -/
def weightInside {d : ℕ} {ι : Type*} (a : Rates) (f : ℕ → BlockToeplitz.Symbol d)
    (N M m : ℕ) (H : Matrix ι (Fin d) (Polynomial ℂ)) (z : ℂ) : Matrix ι (Fin d) ℂ :=
  Matrix.of (fun i j => quotient (rateNodes a 0 (M+N)) (numerator a f N M m H i j) z)

def weightOutside {d : ℕ} {ι : Type*} (a : Rates) (f : ℕ → BlockToeplitz.Symbol d)
    (N M m : ℕ) (H : Matrix ι (Fin d) (Polynomial ℂ)) (z : ℂ) : Matrix ι (Fin d) ℂ :=
  Matrix.of (fun i j => -principalPart (rateNodes a 0 (M+N)) (numerator a f N M m H i j) z)

/-- The jump identity extends throughout the common holomorphic domain
away from the finite set of rate nodes. -/
theorem weight_extension_jump (a : Rates) {d : ℕ} {ι : Type*}
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ)
    (H : Matrix ι (Fin d) (Polynomial ℂ)) {z : ℂ}
    (hz : ∀ b∈rateNodes a 0 (M+N),z≠b) :
    weightInside a f N M m H z-weightOutside a f N M m H z=evaluate H z*matrixWeight a f N M m z := by
  ext i j
  change quotient (rateNodes a 0 (M+N)) (numerator a f N M m H i j) z -
    -principalPart (rateNodes a 0 (M+N)) (numerator a f N M m H i j) z=_
  rw [source_integrand_eq a f N M m H i j z,division_identity _ _ hz]
  ring

/-- Exact source Cauchy jump on the contour, in its matrix order. -/
theorem weight_boundary_jump {a : Rates} {R : ℝ} {C : Contour} (hC : RateContour a R C)
    {d : ℕ} {ι : Type*} (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ)
    (H : Matrix ι (Fin d) (Polynomial ℂ)) {z : ℂ} (hz : z∈C.trace) :
    weightInside a f N M m H z-weightOutside a f N M m H z=evaluate H z*matrixWeight a f N M m z :=
  weight_extension_jump a f N M m H (fun b hb hzb => (rateNodes_inside hC 0 (M+N) b hb).1 (hzb ▸ hz))

end InhomogeneousModels.BlockToeplitzRHP
