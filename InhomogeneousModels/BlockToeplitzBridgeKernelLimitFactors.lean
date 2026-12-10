module

public import InhomogeneousModels.BlockToeplitzBridgeKernelLimitContour

/-! The factorized scalar limit of Theorem 13.7, expanded into the explicit
Bernoulli and geometric products of Theorem 2.50. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace InhomogeneousModels.BridgeScalar

open BesselKernelLimit (doubleContourIntegral)

/-- The explicit high, low, and geometric factors in Theorem 2.50. -/
def limitFactorProduct {A B : ℕ} (α : Fin A → ℝ) (β : Fin B → ℝ)
    (H : Finset (Fin A)) (w z : ℂ) : ℂ :=
  (∏ i∈H, (linearFactor (α i) w)⁻¹) *
    (∏ i∈Hᶜ, (linearFactor (α i) z)⁻¹) *
      ∏ i, (1 + (β i : ℂ) - (β i : ℂ)*z)

/-- The monic normalization in `Sm` cancels the constant high slopes in
`Sp`, leaving exactly the three explicit products from Theorem 2.50. -/
theorem inverse_factor_product_eq_limitFactorProduct {A B : ℕ}
    (α : Fin A → ℝ) (β : Fin B → ℝ) (H : Finset (Fin A))
    (hα : ∀ i∈H, α i ≠ 0) (w z : ℂ) :
    (minusFactor α H w)⁻¹ * (plusFactor α β (Fin.elim0 : Fin 0 → ℝ) H z)⁻¹ =
      limitFactorProduct α β H w z := by
  have hh : (∏ i∈H, linearFactor (α i) w) =
      (∏ i∈H, (α i : ℂ)) * minusFactor α H w := by
    rw [minusFactor, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i hi => linearFactor_eq (α i) (hα i hi) w)
  have ht : (∏ i : Fin 0, exponentialFactor ((Fin.elim0 : Fin 0 → ℝ) i) z)=1 := by simp
  unfold limitFactorProduct
  rw [Finset.prod_inv_distrib, hh, Finset.prod_inv_distrib]
  simp only [plusFactor, ht, mul_one, mul_inv_rev, ← Finset.prod_inv_distrib (s := Finset.univ),
    geometricFactor, inv_inv]
  ring

/-- The literal limiting density in the scalar source display, with its
explicit high/low/geometry factor products. Outer variable `w` comes first. -/
def sourceLimitDensity (a : Rates) (steps : ℕ → DiscreteStep) {A B m : ℕ}
    (α : Fin A → ℝ) (β : Fin B → ℝ) (H : Finset (Fin A))
    (q u : Fin (m+1) × ℕ) (wz : ℂ × ℂ) : ℂ :=
  limitFactorProduct α β H wz.1 wz.2 * discreteSymbol steps (u.1.val+1) (m+2) (1-wz.1) *
    discreteSymbol steps 0 (q.1.val+1) (1-wz.2) *
      (p a u.2 (1-wz.1)/p a (q.2+1) (1-wz.2)) / (wz.2-wz.1)

                                                                    
                                           
def sourceLimitKernel (a : Rates) (steps : ℕ → DiscreteStep) {A B m : ℕ}
    (α : Fin A → ℝ) (β : Fin B → ℝ) (H : Finset (Fin A))
    (outer inner : Contour) (q u : Fin (m+1) × ℕ) : ℂ :=
  shiftedPropagation a steps q u - (a.atSite q.2 : ℂ)⁻¹ *
    doubleContourIntegral outer inner (sourceLimitDensity a steps α β H q u)

theorem shiftedLimitDensity_eq_sourceLimitDensity (a : Rates) (steps : ℕ → DiscreteStep)
    {A B m : ℕ} (α : Fin A → ℝ) (β : Fin B → ℝ) (H : Finset (Fin A))
    (hα : ∀ i∈H, α i ≠ 0) (q u : Fin (m+1) × ℕ) :
    shiftedLimitDensity a steps (plusFactor α β (Fin.elim0 : Fin 0 → ℝ) H)
      (minusFactor α H) q u = sourceLimitDensity a steps α β H q u := by
  funext wz
  unfold shiftedLimitDensity sourceLimitDensity
  rw [← inverse_factor_product_eq_limitFactorProduct α β H hα]
  ring

/-- Exact specialization of the scalar factorized limit to the literal
Theorem 2.50 display. -/
theorem shiftedLimitKernel_eq_sourceLimitKernel (a : Rates) (steps : ℕ → DiscreteStep)
    {A B m : ℕ} (α : Fin A → ℝ) (β : Fin B → ℝ) (H : Finset (Fin A))
    (hα : ∀ i∈H, α i ≠ 0) (outer inner : Contour) (q u : Fin (m+1) × ℕ) :
    shiftedLimitKernel a steps (plusFactor α β (Fin.elim0 : Fin 0 → ℝ) H)
      (minusFactor α H) outer inner q u = sourceLimitKernel a steps α β H outer inner q u := by
  unfold shiftedLimitKernel sourceLimitKernel
  rw [shiftedLimitDensity_eq_sourceLimitDensity a steps α β H hα q u]

end InhomogeneousModels.BridgeScalar
