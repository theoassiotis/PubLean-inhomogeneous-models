module

public import InhomogeneousModels.BridgeScalarParametersAnalytic
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators

/-! The exact S− growth condition in Proposition13.17, including M=0.
The finite high-index set has cardinal M and produces a monic degree-M
polynomial; the complex cobounded asymptotic is imported from Mathlib. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels.BridgeScalar

variable {A : ℕ}

def minusPolynomial (α : Fin A → ℝ) (H : Finset (Fin A)) : Polynomial ℂ :=
  ∏ i ∈ H, (Polynomial.X + Polynomial.C ((1-(α i : ℂ))/(α i : ℂ)))

theorem minusPolynomial_eval (α : Fin A → ℝ) (H : Finset (Fin A)) (z : ℂ) :
    (minusPolynomial α H).eval z = minusFactor α H z := by
  simp [minusPolynomial,minusFactor,highFactor,Polynomial.eval_prod]

theorem minusPolynomial_monic (α : Fin A → ℝ) (H : Finset (Fin A)) :
    (minusPolynomial α H).Monic :=
  Polynomial.monic_prod_of_monic H _ (fun i _ => Polynomial.monic_X_add_C _)

theorem minusPolynomial_natDegree (α : Fin A → ℝ) (H : Finset (Fin A)) :
    (minusPolynomial α H).natDegree = H.card := by
  rw [minusPolynomial,Polynomial.natDegree_prod_of_monic H _
    (fun i _ => Polynomial.monic_X_add_C _)]
  simp

/-- Literal scalar growth S−(z)~z^M as |z|→∞, not a coefficient-only
surrogate for the source asymptotic. -/
theorem minusFactor_asymptotic (α : Fin A → ℝ) (H : Finset (Fin A)) :
    Asymptotics.IsEquivalent (Bornology.cobounded ℂ) (minusFactor α H)
      (fun z => z^H.card) := by
  have h := Polynomial.isEquivalent_cobounded_leading_monomial (P := minusPolynomial α H)
  simpa only [minusPolynomial_eval,(minusPolynomial_monic α H).leadingCoeff,
    minusPolynomial_natDegree,one_mul] using h

end InhomogeneousModels.BridgeScalar
