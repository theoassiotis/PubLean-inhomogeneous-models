module

public import InhomogeneousModels.VirtualArrayCorrelationsSummability
public import DetStructures.CountableEnsemble.Bounds
public import DetStructures.Convolutions.Virtual

/-! A signed legal-array law from terminal polynomial moments and total mass one.
All virtual Gram and spatial propagation sums are proved convergent. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace InhomogeneousModels.VirtualArrayCorrelations

/-- The finite recursive sums grow polynomially in the endpoint. -/
theorem iteratedSum_le_polynomial (a : Rates) (k x : ℕ) :
    DetStructures.iteratedSum a.toDetEnvironment k x ≤ a.lower⁻¹ ^ k * (x + 1 : ℝ) ^ k := by
  induction k generalizing x with
  | zero => simp [DetStructures.iteratedSum]
  | succ k ih =>
    have hL : 0 ≤ a.lower⁻¹ := (inv_pos.mpr a.lowerPositive).le
    have hB : 0 ≤ a.lower⁻¹ * (a.lower⁻¹ ^ k * (x + 1 : ℝ) ^ k) := by positivity
    calc
      DetStructures.iteratedSum a.toDetEnvironment (k + 1) x ≤
          ∑ _y ∈ Finset.range x, a.lower⁻¹ * (a.lower⁻¹ ^ k * (x + 1 : ℝ) ^ k) := by
        apply Finset.sum_le_sum
        intro y hy
        have hyx : (y + 1 : ℝ) ≤ x + 1 := by
          exact_mod_cast Nat.succ_le_succ (Finset.mem_range.mp hy).le
        apply mul_le_mul
        · exact inv_anti₀ a.lowerPositive (a.lower_le y)
        · exact (ih y).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hyx k) (pow_nonneg hL k))
        · exact DetStructures.CountableEnsemble.iteratedSum_nonneg _ _ _
        · exact hL
      _ = (x : ℝ) * (a.lower⁻¹ * (a.lower⁻¹ ^ k * (x + 1 : ℝ) ^ k)) := by simp
      _ ≤ (x + 1 : ℝ) * (a.lower⁻¹ * (a.lower⁻¹ ^ k * (x + 1 : ℝ) ^ k)) :=
        mul_le_mul_of_nonneg_right (by linarith) hB
      _ = a.lower⁻¹ ^ (k + 1) * (x + 1 : ℝ) ^ (k + 1) := by rw [pow_succ, pow_succ]; ring

/-- Polynomial growth of the actual virtual convolution powers. -/
theorem virtualConvolution_abs_le_polynomial (a : Rates) (k x : ℕ) :
    |DetStructures.CV.virtualConvolution a.toDetEnvironment k x| ≤
      a.lower⁻¹ ^ k * (x + 1 : ℝ) ^ k := by
  rw [DetStructures.CV.virtualConvolution_eq_iteratedSum, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (DetStructures.CountableEnsemble.iteratedSum_nonneg _ _ _)]
  exact iteratedSum_le_polynomial a k x

/-- Polynomial growth of each positive spatial convolution power. -/
theorem spatialConvolution_abs_le_polynomial (a : Rates) (k y x : ℕ) :
    |DetStructures.CV.spatialConvolution a.toDetEnvironment (k + 1) y x| ≤
      ((a.atSite y)⁻¹ * a.lower⁻¹ ^ k) * (x + 1 : ℝ) ^ k := by
  calc
    _ ≤ (a.atSite y)⁻¹ * DetStructures.iteratedSum a.toDetEnvironment k x :=
      DetStructures.CountableEnsemble.spatialConvolution_abs_le _ _ _ _
    _ ≤ (a.atSite y)⁻¹ * (a.lower⁻¹ ^ k * (x + 1 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left (iteratedSum_le_polynomial a k x) (inv_pos.mpr (a.atSite_pos y)).le
    _ = _ := by ring

private theorem summable_polynomial_multiplier {f g : ℕ → ℝ} {A : ℝ} {d : ℕ}
    (hbound : ∀ x, |g x| ≤ A * (x + 1 : ℝ) ^ d)
    (hs : Summable (fun x => |f x| * (x + 1 : ℝ) ^ d)) :
    Summable (fun x => g x * f x) := by
  apply summable_norm_iff.mp
  apply (hs.mul_left A).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro x
  rw [Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ (A * (x + 1 : ℝ) ^ d) * |f x| :=
      mul_le_mul_of_nonneg_right (hbound x) (abs_nonneg _)
    _ = _ := by ring

/-- Every virtual terminal pairing converges absolutely under a matching scalar moment. -/
theorem virtual_terminal_summable (a : Rates) {f : ℕ → ℝ} (k : ℕ)
    (hs : Summable (fun x => |f x| * (x + 1 : ℝ) ^ k)) :
    Summable (fun x => DetStructures.CV.virtualConvolution a.toDetEnvironment k x * f x) :=
  summable_polynomial_multiplier (virtualConvolution_abs_le_polynomial a k) hs

/-- All spatial terminal convolutions converge under scalar polynomial moments,
including the literal zero-step delta. -/
theorem spatial_terminal_summable (a : Rates) {f : ℕ → ℝ}
    (hs : ∀ d : ℕ, Summable (fun x => |f x| * (x + 1 : ℝ) ^ d)) (k y : ℕ) :
    Summable (fun x => DetStructures.CV.spatialConvolution a.toDetEnvironment k y x * f x) := by
  cases k with
  | zero =>
    apply summable_of_ne_finset_zero (s := {y})
    intro x hx
    have hxy : x ≠ y := by simpa only [Finset.mem_singleton] using hx
    simp [DetStructures.CV.spatialConvolution, DetStructures.delta, Ne.symm hxy]
  | succ k => exact summable_polynomial_multiplier (spatialConvolution_abs_le_polynomial a k y) (hs k)

/-- Canonical infinite Gram matrix determined by the real terminal family. -/
def momentGram (a : Rates) {N : ℕ} (Ψ : Fin (N + 1) → ℕ → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun i j =>
  ∑' x, DetStructures.CV.virtualConvolution a.toDetEnvironment i.rev.val x * Ψ j x

/-- Canonical propagated terminal family at every physical array site. -/
def momentPropagated (a : Rates) {N : ℕ} (Ψ : Fin (N + 1) → ℕ → ℝ)
    (p : FiniteArraySite (N + 1)) (i : Fin (N + 1)) : ℝ :=
  ∑' x, DetStructures.CV.spatialConvolution a.toDetEnvironment (N - p.1.val) p.2 x * Ψ i x

/-- SignedArrayLaw from scalar polynomial moments and the actual total mass.
The Gram and propagation convergence and determinant normalization are proved,
and no positivity hypothesis is imposed. -/
theorem signedArrayLaw_of_moments (a : Rates) {N : ℕ} (Ψ : Fin (N + 1) → ℕ → ℝ)
    (hs : ∀ i d, Summable (fun x : ℕ => |Ψ i x| * (x + 1 : ℝ) ^ d))
    (htotal : HasSum (weight a Ψ) 1) :
    SignedArrayLaw (fun z => (weight a Ψ z : ℂ)) := by
  have hsa := weight_abs_summable_of_moments a Ψ (fun i => hs i (rowDegree (N + 1)))
  have hG (i j : Fin (N + 1)) : HasSum (fun x =>
      DetStructures.CV.virtualConvolution a.toDetEnvironment i.rev.val x * Ψ j x)
      (momentGram a Ψ i j) := (virtual_terminal_summable a _ (hs j _)).hasSum
  have hF (p : FiniteArraySite (N + 1)) (i : Fin (N + 1)) : HasSum (fun x =>
      DetStructures.CV.spatialConvolution a.toDetEnvironment (N - p.1.val) p.2 x * Ψ i x)
      (momentPropagated a Ψ p i) := (spatial_terminal_summable a (hs i) _ _).hasSum
  have hdet : (momentGram a Ψ).det = 1 :=
    (total_eq_gram_det a Ψ hsa (momentGram a Ψ) hG).symm.trans htotal.tsum_eq
  have h := signedArrayLaw_of_scalar_inputs a Ψ hsa (momentGram a Ψ)
    (by rw [hdet]; norm_num) (momentPropagated a Ψ) hG hF
  have he : normalizedWeight a Ψ = fun z => (weight a Ψ z : ℂ) := by
    funext z
    simp only [normalizedWeight, htotal.tsum_eq, div_one]
  rw [he] at h
  exact h

end InhomogeneousModels.VirtualArrayCorrelations
