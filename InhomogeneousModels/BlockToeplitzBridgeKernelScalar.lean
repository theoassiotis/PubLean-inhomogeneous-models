module

public import InhomogeneousModels.BlockToeplitzBridgeKernelIntegral
public import InhomogeneousModels.BridgeScalarProbability

/-! Scalar form of (132) and its application to the actual killed bridge
in Definition 2.49. Every interval uses its chronological step factors. -/

@[expose] public section

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace InhomogeneousModels.BridgeScalar

open BlockToeplitzBridge BlockToeplitzPolynomial

/-- The scalar chronological product is the matrix interval product at `p=1`. -/
theorem intervalSymbol_bridgeSymbols (steps : ℕ → DiscreteStep) (s t : ℕ) :
    intervalSymbol (bridgeSymbols steps) s t = scalarSymbol (discreteSymbol steps s t) := by
  have h (k : ℕ) : symbolSegment (bridgeSymbols steps) s k =
      scalarSymbol (discreteSymbol steps s (s+k)) := by
    induction k with
    | zero =>
      funext z
      ext i j
      have he : i=j := Subsingleton.elim _ _
      simp [symbolSegment, scalarSymbol, discreteSymbol, Matrix.one_apply, he]
    | succ k ih =>
      funext z
      ext i j
      simp only [symbolSegment, ih, bridgeSymbols, scalarSymbol, Matrix.mul_apply, Fin.sum_univ_one]
      unfold discreteSymbol
      rw [show s+(k+1) = s+k+1 from by omega, Finset.prod_Ico_succ_top (show s≤s+k by omega)]
  unfold intervalSymbol
  rw [h]
  by_cases ht : s≤t
  · rw [Nat.add_sub_of_le ht]
  · have hsub : t-s = 0 := by omega
    have hI : Finset.Ico s t = ∅ := Finset.Ico_eq_empty_of_le (Nat.le_of_not_ge ht)
    rw [hsub, Nat.add_zero]
    congr 1
    funext z
    simp [discreteSymbol, hI]

/-- The scalar polynomial reproducing kernel in the source `(w,z)` order. -/
def scalarReproducingKernel (a : Rates) (C : Contour) (steps : ℕ → DiscreteStep)
    (N M m : ℕ) (w z : ℂ) : ℂ :=
  reproducingKernel a C (bridgeSymbols steps) N M m w z 0 0

                                                                         
                                                                         
def scalarIntegralKernel (a : Rates) (C : Contour) (steps : ℕ → DiscreteStep)
    (N M m : ℕ) (q u : Fin (m+1) × ℕ) : ℂ :=
  (if u.1<q.1 then (a.atSite q.2 : ℂ)⁻¹*C.integral (fun z =>
    p a u.2 z/p a (q.2+1) z * discreteSymbol steps (u.1.val+1) (q.1.val+1) z) else 0) -
  (a.atSite q.2 : ℂ)⁻¹*C.integral (fun w => C.integral (fun z =>
    discreteSymbol steps (u.1.val+1) (m+2) w * scalarReproducingKernel a C steps N M m w z *
      discreteSymbol steps 0 (q.1.val+1) z * (p a u.2 w/(p a (M+N) w*p a (q.2+1) z))))

/-- The scalar contour formula is equal entrywise to (141). -/
theorem sourceKernel_eq_scalarIntegralKernel {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {steps : ℕ → DiscreteStep} (N M m : ℕ)
    (hf : HolomorphicPrefix R (bridgeSymbols steps) (m+1)) (q u : Fin (m+1) × ℕ) :
    sourceKernel a C (bridgeSymbols steps) N M m q u = scalarIntegralKernel a C steps N M m q u := by
  have h := sourceKernel_eq_blockIntegralKernel hC N M m hf q.1 u.1 q.2 u.2 (0 : Fin 1) (0 : Fin 1)
  simpa only [Nat.mul_one, Fin.val_zero, Nat.add_zero, Prod.eta, blockIntegralKernel,
    Matrix.of_apply, intervalSymbol_bridgeSymbols, scalarSymbol, Matrix.mul_apply,
    Fin.sum_univ_one, scalarReproducingKernel, scalarIntegralKernel] using h

/-- Exact finite-size inclusion probabilities for the literal scalar bridge
in Definition 2.49, with the polynomial reproducing form of (132). -/
theorem scalarIntegral_correlations {a : Rates} {R : ℝ} {C : Contour}
    (hR : a.spread<R) (hC : RateContour a R C) {steps : ℕ → DiscreteStep} (N M m : ℕ)
    (hf : HolomorphicPrefix R (bridgeSymbols steps) (m+1))
    (hp : Positivity a C (bridgeSymbols steps) N M m) {k : ℕ}
    (sites : Fin k → Fin (m+1) × ℕ) (hsites : Function.Injective sites) :
    ((law a C (bridgeSymbols steps) N M m (occupationEvent (n := 1*N) sites)).toReal : ℂ) =
      (Matrix.of (fun i j => scalarIntegralKernel a C steps N M m (sites i) (sites j))).det := by
  simpa only [sourceKernel_eq_scalarIntegralKernel hC N M m hf] using
    source_correlations hR hC N M m hf hp sites hsites

end InhomogeneousModels.BridgeScalar
