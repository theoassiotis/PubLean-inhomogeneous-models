module

public import InhomogeneousModels.BesselKernelLimitBridge
public import Mathlib.Topology.Instances.Matrix

/-! The conjugating prefactors in Section 14 cancel in every finite kernel
determinant. Transposition from the §14 position convention also cancels.
This gives the correlation-determinant limit in the literal equation (13)
convention, before any discrete Bessel DPP identification. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter Set
namespace InhomogeneousModels
namespace BesselKernelLimit
open BesselRateLimit

theorem conjugatingWeight_ne_zero (a : Rates) (ζ : ℝ) (hζ : ζ ≠ 0)
    {N : ℕ} (hN : N ≠ 0) (x : ℤ) : conjugatingWeight a ζ N x ≠ 0 := by
  apply div_ne_zero
  · exact pow_ne_zero _ (div_ne_zero (by exact_mod_cast hN) (by exact_mod_cast hζ))
  · exact ratePrefix_ne_zero a _

/-- Exact simultaneous row/column conjugation, with transposition. -/
theorem det_gauge_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (c : ι → ℂ) (hc : ∀ i, c i ≠ 0) :
    Matrix.det (fun i j => (c i / c j) * A j i) = A.det := by
  calc
    _ = (∏ i, c i) * Matrix.det (fun i j => (c j)⁻¹ * A j i) := by
      have h := Matrix.det_mul_column c (fun i j => (c j)⁻¹ * A j i)
      have he : Matrix.of (fun i j => c i * ((c j)⁻¹ * A j i)) =
          (fun i j => c i * ((c j)⁻¹ * A j i) : Matrix ι ι ℂ) := by ext i j; rfl
      rw [he] at h
      simpa only [div_eq_mul_inv, mul_assoc] using h
    _ = (∏ i, c i) * ((∏ i, (c i)⁻¹) * A.transpose.det) := by
      congr 1
      exact Matrix.det_mul_row (fun i => (c i)⁻¹) A.transpose
    _ = _ := by
      rw [Matrix.det_transpose, ← mul_assoc, ← Finset.prod_mul_distrib]
      simp [hc]

                                                                          
                                                                              
theorem rowKernel_det_tendsto {a : Rates} {C I : Contour}
    (hCI : CorrelationContours a C I ∅ ∅) (ζ : ℝ) (hζ : 0 < ζ) (ā : ℝ)
    (hmean : Tendsto (rateMean a) atTop (𝓝 ā)) {m : ℕ} (sites : Fin m → ℤ) :
    Tendsto (fun N => Matrix.det (fun i j : Fin m => rowKernel a C I continuousSymbol N
      (shortTime ζ hζ.le N, shiftedSite N (sites i))
      (shortTime ζ hζ.le N, shiftedSite N (sites j))))
      atTop (𝓝 (Matrix.det (fun i j : Fin m => limitingIntegral ζ ā (sites i) (sites j)))) := by
  have hentry : ∀ i j : Fin m, Tendsto
      (fun N => gaugedRowKernel a C I ζ hζ.le N (sites i) (sites j))
      atTop (𝓝 (limitingIntegral ζ ā (sites i) (sites j))) :=
    fun i j => gaugedRowKernel_tendsto hCI ζ hζ ā hmean _ _
  have hmatrix : Tendsto
      (fun N => (fun i j : Fin m => gaugedRowKernel a C I ζ hζ.le N (sites i) (sites j)))
      atTop (𝓝 (fun i j : Fin m => limitingIntegral ζ ā (sites i) (sites j))) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (hentry i))
  have hcont : Continuous (Matrix.det : Matrix (Fin m) (Fin m) ℂ → ℂ) := continuous_id.matrix_det
  have hdet := (hcont.tendsto (fun i j : Fin m => limitingIntegral ζ ā (sites i) (sites j))).comp hmatrix
  apply hdet.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact det_gauge_transpose _ (fun i => conjugatingWeight a ζ N (sites i))
    (fun i => conjugatingWeight_ne_zero a ζ hζ.ne' hN.ne' (sites i))

end BesselKernelLimit
end InhomogeneousModels
