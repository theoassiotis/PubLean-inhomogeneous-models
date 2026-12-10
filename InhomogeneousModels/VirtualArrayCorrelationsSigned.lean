module

public import InhomogeneousModels.VirtualArrayCorrelationsKernel

@[expose] public section
open scoped BigOperators Topology
open Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace InhomogeneousModels.VirtualArrayCorrelations

/-- Real signed masses normalized by their actual total. -/
def normalizedWeight (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (z : Array (N+1)) : ℂ := (weight a Ψ z / (∑' q, weight a Ψ q) : ℝ)

                                                                          
                                                                        
                                        
theorem signedArrayLaw_of_kernel_tendsto (a : Rates) {N : ℕ}
    (Ψ : Fin (N+1) → ℕ → ℝ)
    (hs : Summable (fun z => |weight a Ψ z|)) (hZ : (∑' z, weight a Ψ z) ≠ 0)
    (K : FiniteArraySite (N+1) → FiniteArraySite (N+1) → ℝ)
    (hK : ∀ p q, Tendsto (fun B => cutoffKernel a Ψ B p q) atTop (𝓝 (K p q))) :
    SignedArrayLaw (normalizedWeight a Ψ) := by
  have hw : Summable (weight a Ψ) := summable_norm_iff.mp (by
    simpa only [Real.norm_eq_abs] using hs)
  refine ⟨?_,?_,?_,(fun p q => (K p q : ℂ)),?_⟩
  · intro z
    simp [normalizedWeight]
  · simpa only [normalizedWeight,Complex.ofReal_re,abs_div] using
      hs.div_const |∑' z, weight a Ψ z|
  · simpa only [normalizedWeight,Complex.ofReal_re,div_self hZ] using
      hw.hasSum.div_const (∑' z, weight a Ψ z)
  · intro m sites hinj
    have h := correlations_of_kernel_tendsto a Ψ hs hZ K hK sites hinj
    have hnum : (∑' z : Array (N+1),
        if ∀ i, finiteArrayOccupies z (sites i) then
          weight a Ψ z / (∑' q, weight a Ψ q) else 0) =
        (∑' z : Array (N+1), if ∀ i, finiteArrayOccupies z (sites i) then weight a Ψ z else 0) /
          (∑' q, weight a Ψ q) := by
      rw [← tsum_div_const]
      apply tsum_congr
      intro z
      split_ifs <;> simp only [zero_div]
    simp only [normalizedWeight,Complex.ofReal_re]
    rw [hnum]
    rw [h]
    exact Complex.ofRealHom.map_det (Matrix.of (fun i j => K (sites i) (sites j)))

/-- SignedArrayLaw from scalar basis/propagation inputs. Model-specific
Assumption (A), realness of contour terminals, and analytic estimates remain
separate obligations supplied when this theorem is instantiated. -/
theorem signedArrayLaw_of_scalar_inputs (a : Rates) {N : ℕ}
    (Ψ : Fin (N+1) → ℕ → ℝ) (hs : Summable (fun z => |weight a Ψ z|))
    (G : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hdet : G.det ≠ 0)
    (F : FiniteArraySite (N+1) → Fin (N+1) → ℝ)
    (hG : ∀ i j, HasSum (fun x => DetStructures.CV.virtualConvolution a.toDetEnvironment i.rev.val x * Ψ j x)
      (G i j))
    (hF : ∀ p i, HasSum (fun x => DetStructures.CV.spatialConvolution a.toDetEnvironment
      (N-p.1.val) p.2 x * Ψ i x) (F p i)) :
    SignedArrayLaw (normalizedWeight a Ψ) := by
  have hZ : (∑' z, weight a Ψ z) ≠ 0 := by
    rw [total_eq_gram_det a Ψ hs G hG]
    exact hdet
  exact signedArrayLaw_of_kernel_tendsto a Ψ hs hZ (limitKernel a G F)
    (cutoffKernel_tendsto a Ψ G hdet F hG hF)

end InhomogeneousModels.VirtualArrayCorrelations
