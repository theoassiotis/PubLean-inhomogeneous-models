module

public import InhomogeneousModels.BridgeRHPAnalyticBounds
public import Mathlib.Algebra.BigOperators.Intervals

/-! Exact factorization before taking norms. Keeping the rate products
inside each factor is essential for the conjugated outer-circle estimate. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace InhomogeneousModels.BridgeRHP

def tailRateProduct (a : Rates) (M N : ℕ) : ℝ :=
  ∏ k∈Finset.Ico M (M+N),a.atSite k

theorem rateProduct_split (a : Rates) (M N : ℕ) :
    rateProduct a (M+N)=rateProduct a M*tailRateProduct a M N :=
  (Finset.prod_range_mul_prod_Ico a.atSite (by omega)).symm

theorem shiftedProduct_split (a : Rates) (M N : ℕ) (z : ℂ) :
    shiftedProduct a (Finset.range (M+N)) z =
      shiftedProduct a (Finset.range M) z * shiftedProduct a (Finset.Ico M (M+N)) z :=
  (Finset.prod_range_mul_prod_Ico (fun k => z+(a.atSite k : ℂ)-1) (by omega)).symm

theorem tailRateProduct_pos (a : Rates) (M N : ℕ) : 0<tailRateProduct a M N :=
  Finset.prod_pos (fun k _ => a.atSite_pos k)

theorem shiftedProduct_ne_zero {a : Rates} {c : ℝ} (hc : 0≤c)
    (ha : BridgeScalar.CoreBounds a c) (S : Finset ℕ) (z : ℂ) (hz : c<‖z‖) :
    shiftedProduct a S z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  apply norm_pos_iff.mp
  have hh := shifted_norm_ge hc ha k z
  linarith

theorem p_ne_zero {a : Rates} {c : ℝ} (hc : 0≤c) (ha : BridgeScalar.CoreBounds a c)
    (n : ℕ) (z : ℂ) (hz : c<‖z‖) : p a n (1-z)≠0 := by
  rw [p_shifted_eq]
  apply div_ne_zero (shiftedProduct_ne_zero hc ha _ z hz)
  exact_mod_cast (rateProduct_pos a n).ne'

theorem inner_conjugated_factorization (a : Rates) (n : ℕ) (z : ℂ) :
    (rateProduct a n : ℂ)^2 * p a n (1-z) =
      ∏ k∈Finset.range n, (a.atSite k : ℂ)*(z+(a.atSite k : ℂ)-1) := by
  rw [p_shifted_eq,Finset.prod_mul_distrib]
  simp only [← Complex.ofReal_prod]
  have hn : (rateProduct a n : ℂ)≠0 := by exact_mod_cast (rateProduct_pos a n).ne'
  change _ = (rateProduct a n : ℂ)*shiftedProduct a (Finset.range n) z
  field_simp

theorem outer_factorization {a : Rates} {c : ℝ} (hc : 0≤c)
    (ha : BridgeScalar.CoreBounds a c) (M N : ℕ) (z : ℂ) (hz : c<‖z‖) :
    p a M (1-z)^2 / p a (M+N) (1-z) =
      (∏ k∈Finset.range M, (z+(a.atSite k : ℂ)-1)/(a.atSite k : ℂ)) *
      (∏ k∈Finset.Ico M (M+N), (a.atSite k : ℂ)/(z+(a.atSite k : ℂ)-1)) := by
  have hA : (rateProduct a M : ℂ)≠0 := by exact_mod_cast (rateProduct_pos a M).ne'
  have hB : (tailRateProduct a M N : ℂ)≠0 := by exact_mod_cast (tailRateProduct_pos a M N).ne'
  have hQ := shiftedProduct_ne_zero hc ha (Finset.range M) z hz
  have hT := shiftedProduct_ne_zero hc ha (Finset.Ico M (M+N)) z hz
  simp only [Finset.prod_div_distrib]
  simp only [← Complex.ofReal_prod]
  change _ = (shiftedProduct a (Finset.range M) z/(rateProduct a M : ℂ)) *
    ((tailRateProduct a M N : ℂ)/shiftedProduct a (Finset.Ico M (M+N)) z)
  rw [p_shifted_eq,p_shifted_eq,shiftedProduct_split,rateProduct_split,Complex.ofReal_mul]
  field_simp

theorem outer_conjugated_factorization {a : Rates} {c : ℝ} (hc : 0≤c)
    (ha : BridgeScalar.CoreBounds a c) (M N : ℕ) (z : ℂ) (hz : c<‖z‖) :
    ((rateProduct a (M+N) : ℂ)⁻¹)^2 * (p a M (1-z)^2 / p a (M+N) (1-z)) =
      (∏ k∈Finset.range M, (z+(a.atSite k : ℂ)-1)/(a.atSite k : ℂ)^3) *
      (∏ k∈Finset.Ico M (M+N), ((a.atSite k : ℂ)*(z+(a.atSite k : ℂ)-1))⁻¹) := by
  have hA : (rateProduct a M : ℂ)≠0 := by exact_mod_cast (rateProduct_pos a M).ne'
  have hB : (tailRateProduct a M N : ℂ)≠0 := by exact_mod_cast (tailRateProduct_pos a M N).ne'
  have hQ := shiftedProduct_ne_zero hc ha (Finset.range M) z hz
  have hT := shiftedProduct_ne_zero hc ha (Finset.Ico M (M+N)) z hz
  simp only [Finset.prod_div_distrib,Finset.prod_pow,Finset.prod_inv_distrib,
    Finset.prod_mul_distrib]
  simp only [← Complex.ofReal_prod]
  change _ = (shiftedProduct a (Finset.range M) z/(rateProduct a M : ℂ)^3) *
    ((tailRateProduct a M N : ℂ)*shiftedProduct a (Finset.Ico M (M+N)) z)⁻¹
  rw [p_shifted_eq,p_shifted_eq,shiftedProduct_split,rateProduct_split,Complex.ofReal_mul]
  field_simp

end InhomogeneousModels.BridgeRHP
