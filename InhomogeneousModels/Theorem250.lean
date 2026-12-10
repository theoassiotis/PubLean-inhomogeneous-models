module

public import InhomogeneousModels.Theorem250Statement
public import InhomogeneousModels.BridgeScalarKernelConvergence
public import InhomogeneousModels.BridgeScalarRHPDataCD
public import InhomogeneousModels.BlockToeplitzBridgeKernelLimitContour

/-! Theorem 2.50 from the source finite bridge, the scalar Riemann–Hilbert
asymptotic, and the actual probability law of bottom paths. -/
@[expose] public section

noncomputable section
open Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels
open BridgeScalar BlockToeplitzBridge

                                                                      
                                         
theorem theorem250 : Theorem250 := by
  intro a c A B m α β H order hc hc3 ha hp
  obtain ⟨R,η,_hR,hC,hcη,hηc,hZ,hFac,hf,hProb,hY⟩ :=
    source_shiftedSolution_data hc hc3 ha hp m order
  have hη : 0<η := hc.trans_lt hcη
  obtain ⟨r,ρ₀,σ₀,hρ₀,hρr,hrc,hinv,hRσ,hση⟩ :=
    BridgeCircle.exists_source_evaluation_radii hc hc3 hη hηc
  have hηρ := (le_max_right c η).trans_lt hρ₀
  have hρ₁ : ρ₀<1 := by linarith
  have hσ₁ := hinv.trans hRσ
  have hρp := hη.trans hηρ
  have hσp := zero_lt_one.trans hσ₁
  have hα (i : Fin A) (hi : i∈H) : α i ≠ 0 := by
    obtain ⟨b,_,hb,hb₃,_,h⟩ := exists_positive_source_bounds hc hc3 ha hp
    exact (high_positive hb hb₃ h i hi).ne'
  have hFactorKernel (ρ σ : ℝ) (hρ : 0<ρ) (hσ : 0<σ) (q u : Sites m) :
      shiftedLimitKernel a (sourceSteps α β order)
        (plusFactor α β (Fin.elim0 : Fin 0 → ℝ) H) (minusFactor α H)
        (circleContour 0 σ hσ) (circleContour 0 ρ hρ) q u =
      bridgeSourceLimitKernel a α β H order ρ σ hρ hσ q u :=
    shiftedLimitKernel_eq_sourceLimitKernel a (sourceSteps α β order) α β H hα _ _ q u
  have hK (q u : Sites m) : Tendsto
      (fun N => sourceKernel a sourceContour (bridgeSymbols (sourceSteps α β order)) N H.card m q u)
      atTop (𝓝 (bridgeSourceLimitKernel a α β H order ρ₀ σ₀ hρp hσp q u)) := by
    rw [← hFactorKernel]
    exact scalar_sourceKernel_tendsto_of_shiftedSolution hc hc3 ha hcη hηρ hρr hrc hRσ hση hσp
      hC hf hZ hFac (fun n => hY (n+1) (Nat.zero_lt_succ n))
      (fun n _ _ hw hz => scalarReproducingKernel_eq_shifted_rhp hC (n+1) H.card m
        (Nat.zero_lt_succ n) hf (gram_det_ne_zero (hProb (n+1)).1) hz hw) q u
  obtain ⟨ν,μ,hν,hRank,hCorr,hPaths⟩ :=
    source_conditioned_bottom_path_limit hc hc3 ha hp order
      (bridgeSourceLimitKernel a α β H order ρ₀ σ₀ hρp hσp) hK
  refine ⟨η,ν,μ,hη,hηc,hν,hRank,?_,hPaths⟩
  intro ρ σ hρ hσ hηρ' hρ₁' hσ₁' hση' k test hinj
  have hk (x y : Sites m) :
      bridgeSourceLimitKernel a α β H order ρ₀ σ₀ hρp hσp x y =
        bridgeSourceLimitKernel a α β H order ρ σ hρ hσ x y := by
    rw [← hFactorKernel ρ₀ σ₀ hρp hσp, ← hFactorKernel ρ σ hρ hσ]
    exact shiftedLimitKernel_eq_on_source_windows hc ha hcη hf hFac hZ
      (lt_min hηρ hηρ') (max_lt hση hση') (min_le_left _ _) hρ₁ hσ₁ (le_max_left _ _)
      (min_le_right _ _) hρ₁' hσ₁' (le_max_right _ _) x y
  simpa only [hk] using hCorr (k+1) test hinj

end InhomogeneousModels
