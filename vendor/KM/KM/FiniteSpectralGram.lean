module

public import KM.SpectralCoefficients
public import Mathlib.Topology.Instances.Matrix

                                                                        
                                                                            
                                                                         

                                                                            
                                                                               
                                                                   
                                                                              
                                                                    
@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter Matrix
open scoped BigOperators Topology
namespace KM.FiniteSpectralGram
open BoundedPaths SpectralCoefficients

/-- The actual B-site truncation of the degree-N spectral Gram matrix.
Rows index the coefficient functional j; columns index the monomial X^b. -/
def gram (E : Environment) (dual : Bool) (t : ℝ) (N B : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun j b => ∑ k ∈ Finset.range B, moment E dual t (X ^ b.val) k * dualCoeff E dual t j.val k

/-- Entrywise convergence follows from genuine unordered summability of the
actual spectral coefficient series. -/
theorem tendsto_gram_entry (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (N : ℕ) (j b : Fin N) :
    Tendsto (fun B : ℕ => gram E dual t N B j b) atTop (𝓝 ((1 : Matrix (Fin N) (Fin N) ℝ) j b)) := by
  have h := (monomial_dualCoeff_hasSum E dual t ht b.val j.val).tendsto_sum_nat
  simpa only [gram, Matrix.one_apply, Fin.ext_iff, eq_comm] using h

/-- Convergence of the actual finite Gram matrices to the identity, including
N=0. -/
theorem tendsto_gram (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    Tendsto (fun B : ℕ => gram E dual t N B) atTop (𝓝 (1 : Matrix (Fin N) (Fin N) ℝ)) :=
  tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun b => tendsto_gram_entry E dual t ht N j b

/-- The finite spectral normalization determinants converge to one. -/
theorem tendsto_det_gram (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    Tendsto (fun B : ℕ => (gram E dual t N B).det) atTop (𝓝 1) := by
  have hc : Continuous (fun A : Matrix (Fin N) (Fin N) ℝ => A.det) := continuous_id.matrix_det
  simpa only [Matrix.det_one, Function.comp_def] using hc.continuousAt.tendsto.comp (tendsto_gram E dual t ht N)

/-- Every sufficiently large actual truncation has nonzero determinant. -/
theorem eventually_det_gram_ne_zero (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    ∀ᶠ B : ℕ in atTop, (gram E dual t N B).det ≠ 0 :=
  (tendsto_det_gram E dual t ht N).eventually (eventually_ne_nhds (by norm_num : (1 : ℝ) ≠ 0))

theorem exists_cutoff_det_gram_ne_zero (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    ∃ B₀ : ℕ, ∀ B ≥ B₀, (gram E dual t N B).det ≠ 0 :=
  Filter.eventually_atTop.1 (eventually_det_gram_ne_zero E dual t ht N)

/-- The actual nonsingular inverses converge to the identity; eventual
invertibility is proved above, rather than imposed as a hypothesis. -/
theorem tendsto_inv_gram (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    Tendsto (fun B : ℕ => (gram E dual t N B)⁻¹) atTop (𝓝 (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  have hr : ContinuousAt (Ring.inverse : ℝ → ℝ) (1 : ℝ) := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have hc : ContinuousAt (Inv.inv : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ) 1 :=
    continuousAt_matrix_inv _ (by simpa only [Matrix.det_one] using hr)
  simpa only [inv_one, Function.comp_def] using hc.tendsto.comp (tendsto_gram E dual t ht N)

/-- Exact finite inverse identities once the already-proved eventual
nonzero determinant condition holds. -/
theorem gram_mul_inv_of_det_ne_zero (E : Environment) (dual : Bool) (t : ℝ) (N B : ℕ)
    (hB : (gram E dual t N B).det ≠ 0) :
    gram E dual t N B * (gram E dual t N B)⁻¹ = 1 ∧
      (gram E dual t N B)⁻¹ * gram E dual t N B = 1 :=
  ⟨Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB)⟩

/-- Actual finite Gram-inverse correction of the spectral coefficient dual
functions; its definition makes no orthogonality assertion. -/
def correctedDual (E : Environment) (dual : Bool) (t : ℝ) (N B : ℕ) (j : Fin N) (k : ℕ) : ℝ :=
  ∑ a : Fin N, (gram E dual t N B)⁻¹ j a * dualCoeff E dual t a.val k

/-- Exact finite biorthogonality is derived from the actual Gram sum and its
nonzero determinant, with the row/column orientation explicit. -/
theorem correctedDual_biorthogonal (E : Environment) (dual : Bool) (t : ℝ) (N B : ℕ)
    (hB : (gram E dual t N B).det ≠ 0) (j b : Fin N) :
    (∑ k ∈ Finset.range B, moment E dual t (X ^ b.val) k * correctedDual E dual t N B j k) =
      if j = b then 1 else 0 := by
  calc
    _ = ((gram E dual t N B)⁻¹ * gram E dual t N B) j b := by
      simp only [correctedDual, Matrix.mul_apply, gram, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = _ := by rw [(gram_mul_inv_of_det_ne_zero E dual t N B hB).2, Matrix.one_apply]

/-- Thus the genuine finite Gram-corrected families are biorthogonal for
every sufficiently large spatial truncation. -/
theorem eventually_correctedDual_biorthogonal (E : Environment) (dual : Bool) (t : ℝ)
    (ht : 0 ≤ t) (N : ℕ) :
    ∀ᶠ B : ℕ in atTop, ∀ j b : Fin N,
      (∑ k ∈ Finset.range B, moment E dual t (X ^ b.val) k * correctedDual E dual t N B j k) =
        if j = b then 1 else 0 := by
  filter_upwards [eventually_det_gram_ne_zero E dual t ht N] with B hB j b
  exact correctedDual_biorthogonal E dual t N B hB j b

/-- The finite corrected dual functions converge to the actual source
coefficient functions at every fixed index. -/
theorem tendsto_correctedDual (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (N : ℕ) (j : Fin N) (k : ℕ) :
    Tendsto (fun B : ℕ => correctedDual E dual t N B j k) atTop (𝓝 (dualCoeff E dual t j.val k)) := by
  have h := tendsto_finsetSum Finset.univ (fun a ha =>
    (((tendsto_inv_gram E dual t ht N).apply_nhds j).apply_nhds a).mul_const (dualCoeff E dual t a.val k))
  simpa only [correctedDual, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

/-- Actual finite biorthogonal kernel formula before restricting its sites
to the finite spatial window. -/
def kernel (E : Environment) (dual : Bool) (t : ℝ) (N B x y : ℕ) : ℝ :=
  ∑ b : Fin N, moment E dual t (X ^ b.val) x * correctedDual E dual t N B b y

/-- The limiting ascending-monomial spectral kernel. -/
def limitingKernel (E : Environment) (dual : Bool) (t : ℝ) (N x y : ℕ) : ℝ :=
  ∑ b : Fin N, moment E dual t (X ^ b.val) x * dualCoeff E dual t b.val y

/-- Finite Gram-inverse kernels converge at every fixed pair of sites. -/
theorem tendsto_kernel (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (N x y : ℕ) :
    Tendsto (fun B : ℕ => kernel E dual t N B x y) atTop (𝓝 (limitingKernel E dual t N x y)) :=
  tendsto_finsetSum Finset.univ (fun b _ =>
    (tendsto_correctedDual E dual t ht N b y).const_mul (moment E dual t (X ^ b.val) x))

/-- Zero extension of the actual finite-window kernel to all natural sites. -/
def windowKernel (E : Environment) (dual : Bool) (t : ℝ) (N B x y : ℕ) : ℝ :=
  if x < B ∧ y < B then kernel E dual t N B x y else 0

/-- The zero-extended finite windows have the same fixed-site limit. -/
theorem tendsto_windowKernel (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (N x y : ℕ) :
    Tendsto (fun B : ℕ => windowKernel E dual t N B x y) atTop
      (𝓝 (limitingKernel E dual t N x y)) := by
  apply (tendsto_congr' (f₂ := fun B => kernel E dual t N B x y) ?_).2
    (tendsto_kernel E dual t ht N x y)
  filter_upwards [eventually_ge_atTop (max x y + 1)] with B hB
  simp only [windowKernel, ite_eq_left_iff]
  have hx : x < B := by omega
  have hy : y < B := by omega
  simp [hx, hy]

end KM.FiniteSpectralGram
