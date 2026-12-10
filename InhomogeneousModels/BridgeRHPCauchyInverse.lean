module

public import InhomogeneousModels.BridgeRHPCauchyUniform
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Stability of the inverse/exterior times interior combination needed
after undoing the Riemann–Hilbert transformations. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.BridgeRHP.Cauchy

open Ring Filter Set
open scoped Topology

variable {A : Type*} [NormedRing A] [NormOneClass A] [CompleteSpace A]

/-- The actual ring inverse is uniformly bounded in the closed norm-half
ball around the identity. -/
theorem inverse_norm_le_two (x : A) (hx : ‖x - 1‖ ≤ 1/2) : ‖x⁻¹ʳ‖ ≤ 2 := by
  let t := 1 - x
  have htEq : ‖t‖ = ‖x - 1‖ := norm_sub_rev 1 x
  have ht : ‖t‖ ≤ 1/2 := htEq.trans_le hx
  have ht' : ‖t‖ < 1 := by linarith
  have ni : x⁻¹ʳ = ∑' n : ℕ, t^n := by
    have he : x = 1-t := by dsimp [t]; abel
    rw [he, ← geom_series_eq_inverse _ ht']
  rw [ni]
  apply (tsum_geometric_le_of_norm_lt_one t ht').trans
  have h : (1 - ‖t‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ (by linarith : 0 < 1 - ‖t‖)).2 (by linarith)
  simpa only [norm_one, sub_self, zero_add] using h

omit [NormOneClass A] in
theorem inverse_mul_self_of_norm_sub_one_le (x : A) (hx : ‖x - 1‖ ≤ 1/2) :
    x⁻¹ʳ * x = 1 := by
  let t := 1 - x
  have ht : ‖t‖ < 1 := by
    have he : ‖t‖ = ‖x-1‖ := norm_sub_rev 1 x
    rw [he]
    linarith
  have he : x = 1-t := by dsimp [t]; abel
  rw [he, NormedRing.inverse_one_sub _ ht]
  exact (Units.oneSub t ht).inv_val

/-- Error bound for the relative matrix appearing in the reproducing kernel,
with inversion already accounted for. -/
theorem inverse_mul_sub_one_norm_le (x y : A) (hx : ‖x - 1‖ ≤ 1/2) :
    ‖x⁻¹ʳ * y - 1‖ ≤ 2 * (‖x - 1‖ + ‖y - 1‖) := by
  have he : y - x = (y - 1) - (x - 1) := by abel
  calc
    ‖x⁻¹ʳ * y - 1‖ = ‖x⁻¹ʳ * (y - x)‖ := by
      rw [mul_sub, inverse_mul_self_of_norm_sub_one_le x hx]
    _ ≤ ‖x⁻¹ʳ‖ * ‖y-x‖ := norm_mul_le _ _
    _ ≤ 2 * (‖x - 1‖ + ‖y - 1‖) := by
      apply mul_le_mul (inverse_norm_le_two x hx) _ (norm_nonneg _) (by norm_num)
      rw [he, add_comm]
      exact norm_sub_le _ _

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι]

/-- The source block projection has norm at most one for the entry-wise
coordinate, in the operator norm used by the Neumann estimate. -/
theorem matrix_entry_norm_le_opNorm (X : Matrix ι ι ℂ) (i j : ι) :
    ‖X i j‖ ≤ ‖X‖ := by
  classical
  change (‖X i j‖₊ : ℝ) ≤ (‖X‖₊ : ℝ)
  exact_mod_cast
    (calc
      ‖X i j‖₊ ≤ ∑ v : ι, ‖X i v‖₊ :=
        Finset.single_le_sum (f := fun v : ι => ‖X i v‖₊) (fun _ _ => zero_le) (Finset.mem_univ j)
      _ ≤ ‖X‖₊ := by
        rw [Matrix.linfty_opNNNorm_def]
        exact Finset.le_sup (f := fun u : ι => ∑ v : ι, ‖X u v‖₊) (Finset.mem_univ i))

/-- Coordinate version of the relative inverse-product estimate, with the
actual nonsingular inverse of the matrix. -/
theorem matrix_inverse_mul_entry_sub_one_norm_le [DecidableEq ι] [Nonempty ι]
    (X Y : Matrix ι ι ℂ) (hX : ‖X - 1‖ ≤ 1/2) (i j : ι) :
    ‖(X⁻¹ * Y) i j - (1 : Matrix ι ι ℂ) i j‖ ≤ 2 * (‖X - 1‖ + ‖Y - 1‖) := by
  calc
    ‖(X⁻¹ * Y) i j - (1 : Matrix ι ι ℂ) i j‖ ≤ ‖X⁻¹ * Y - 1‖ :=
      (by
        change ‖(X⁻¹ * Y - 1) i j‖ ≤ ‖X⁻¹ * Y - 1‖
        exact matrix_entry_norm_le_opNorm (X⁻¹ * Y - 1) i j)
    _ ≤ _ := by
      rw [Matrix.nonsing_inv_eq_ringInverse]
      exact inverse_mul_sub_one_norm_le X Y hX

/-- An exponential error about the identity implies the same geometric
rate for the selected coordinate of the relative inverse-product matrix. -/
theorem eventually_matrix_inverse_mul_entry_sub_one_bound
    [DecidableEq ι] [Nonempty ι] {J : ℕ → ℂ → Matrix ι ι ℂ}
    {U V : Set ℂ} {q C : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (he : ∀ᶠ n in atTop, ∀ z ∈ U ∪ V, ‖J n z - 1‖ ≤ C*q^n) (i j : ι) :
    ∀ᶠ n in atTop, ∀ zw ∈ U ×ˢ V,
      ‖((J n zw.2)⁻¹ * J n zw.1) i j - (1 : Matrix ι ι ℂ) i j‖ ≤ 4*C*q^n := by
  have hlim : Tendsto (fun n : ℕ => C*q^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C
  have hsmall : ∀ᶠ n in atTop, C*q^n < 1/2 :=
    (tendsto_order.1 hlim).2 (1/2) (by norm_num)
  filter_upwards [he,hsmall] with n hn hn' zw hzw
  have h1 := hn zw.1 (Or.inl hzw.1)
  have h2 := hn zw.2 (Or.inr hzw.2)
  calc
    _ ≤ 2 * (‖J n zw.2 - 1‖ + ‖J n zw.1 - 1‖) :=
      matrix_inverse_mul_entry_sub_one_norm_le _ _ (h2.trans hn'.le) i j
    _ ≤ 2 * (C*q^n + C*q^n) := mul_le_mul_of_nonneg_left (add_le_add h2 h1) (by norm_num)
    _ = _ := by ring

end InhomogeneousModels.BridgeRHP.Cauchy
