module

public import InhomogeneousModels.ScalarDiscrete
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Tactic

                                                                       
                                                                        
                                                                       
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace InhomogeneousModels.BridgeScalar

variable {A B T : ℕ}

def CoreBounds (a : Rates) (c : ℝ) : Prop := 1-c ≤ a.lower ∧ a.upper ≤ 1+c

def Bounds (c : ℝ) (α : Fin A → ℝ) (β : Fin B → ℝ) (t : Fin T → ℝ)
    (H : Finset (Fin A)) : Prop :=
  (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧ (∀ i, 0 ≤ t i) ∧
  (∀ i ∈ H, (2-2*c)⁻¹ < α i ∧ α i < (1+c)⁻¹) ∧
  (∀ i ∉ H, α i < (1-2*c)/(2-2*c)) ∧
  (∀ i, β i < (2*c)⁻¹-1)

/-- Strict finite inequalities with no inverse at c. -/
def PolynomialBounds (c : ℝ) (α : Fin A → ℝ) (β : Fin B → ℝ)
    (t : Fin T → ℝ) (H : Finset (Fin A)) : Prop :=
  (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧ (∀ i, 0 ≤ t i) ∧
  (∀ i ∈ H, 1 < α i*(2-2*c) ∧ α i*(1+c) < 1) ∧
  (∀ i ∉ H, α i*(2-2*c) < 1-2*c) ∧
  (∀ i, 2*c*(β i+1) < 1)

theorem bounds_iff_polynomial {c : ℝ} (hc : 0 < c) (hc3 : c < 1/3)
    (α : Fin A → ℝ) (β : Fin B → ℝ) (t : Fin T → ℝ) (H : Finset (Fin A)) :
    Bounds c α β t H ↔ PolynomialBounds c α β t H := by
  have h2 : 0 < 2-2*c := by linarith
  have h1 : 0 < 1+c := by linarith
  have h0 : 0 < 2*c := by positivity
  simp only [Bounds,PolynomialBounds,inv_eq_one_div,div_lt_iff₀ h2,lt_div_iff₀ h1,
    lt_div_iff₀ h2]
  have he (b : ℝ) : b < 1/(2*c)-1 ↔ 2*c*(b+1) < 1 := by
    rw [lt_sub_iff_add_lt,lt_div_iff₀ h0]
    constructor <;> intro h <;> nlinarith
  simp_rw [he]

def linearFactor (α : ℝ) (z : ℂ) : ℂ := 1-(α : ℂ)+(α : ℂ)*z

def highFactor (α : ℝ) (z : ℂ) : ℂ := z+(1-(α : ℂ))/(α : ℂ)

def geometricFactor (β : ℝ) (z : ℂ) : ℂ := (1+(β : ℂ)-(β : ℂ)*z)⁻¹

def exponentialFactor (t : ℝ) (z : ℂ) : ℂ := Complex.exp ((t : ℂ)*z-(t : ℂ))

def shiftedSymbol (α : Fin A → ℝ) (β : Fin B → ℝ) (t : Fin T → ℝ) (z : ℂ) : ℂ :=
  (∏ i, linearFactor (α i) z) * (∏ i, geometricFactor (β i) z) *
    ∏ i, exponentialFactor (t i) z

def minusFactor (α : Fin A → ℝ) (H : Finset (Fin A)) (z : ℂ) : ℂ :=
  ∏ i ∈ H, highFactor (α i) z

def plusFactor (α : Fin A → ℝ) (β : Fin B → ℝ) (t : Fin T → ℝ)
    (H : Finset (Fin A)) (z : ℂ) : ℂ :=
  (∏ i ∈ H, (α i : ℂ)) * (∏ i ∈ Hᶜ, linearFactor (α i) z) *
    (∏ i, geometricFactor (β i) z) * ∏ i, exponentialFactor (t i) z

theorem linearFactor_eq (α : ℝ) (hα : α ≠ 0) (z : ℂ) :
    linearFactor α z = (α : ℂ)*highFactor α z := by
  unfold linearFactor highFactor
  have h : (α : ℂ) ≠ 0 := by exact_mod_cast hα
  field_simp
  ring

theorem factorization (α : Fin A → ℝ) (β : Fin B → ℝ) (t : Fin T → ℝ)
    (H : Finset (Fin A)) (hα : ∀ i ∈ H, α i ≠ 0) (z : ℂ) :
    shiftedSymbol α β t z = plusFactor α β t H z * minusFactor α H z := by
  have he : (∏ i, linearFactor (α i) z) =
      (∏ i ∈ H, (α i : ℂ)) * (∏ i ∈ H, highFactor (α i) z) *
        ∏ i ∈ Hᶜ, linearFactor (α i) z := by
    rw [← Finset.prod_mul_prod_compl H]
    rw [Finset.prod_congr rfl (fun i hi => linearFactor_eq (α i) (hα i hi) z),
      Finset.prod_mul_distrib]
  rw [shiftedSymbol,he,plusFactor,minusFactor]
  ring

end InhomogeneousModels.BridgeScalar
