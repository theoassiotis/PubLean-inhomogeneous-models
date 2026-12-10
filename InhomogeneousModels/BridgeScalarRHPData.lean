module

public import InhomogeneousModels.BridgeScalarRHPDataFactors
public import InhomogeneousModels.BridgeScalarRHPDataShift
public import InhomogeneousModels.BlockToeplitzBridgeKernelScalar

/-! The actual finite Riemann–Hilbert solutions of the scalar bridge satisfy
the analytic and algebraic inputs to the asymptotic transformation in
Proposition 13.16. The circle and rate-polynomial indexing are literal. -/
@[expose] public section

noncomputable section

open Set MeasureTheory Metric Bornology Filter
open scoped Topology Matrix.Norms.Operator

attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.BridgeScalar

open BlockToeplitz BlockToeplitzBridge BlockToeplitzRHP BridgeRHP

private theorem no_shifted_rateNode {a : Rates} {c : ℝ} (ha : CoreBounds a c)
    (n : ℕ) {z : ℂ} (hz : c < ‖z‖) : ∀ b∈rateNodes a 0 n, 1-z ≠ b := by
  intro b hb he
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
  have h : z = (1:ℂ) - (a.atSite k : ℂ) := by
    linear_combination -he
  have hbound : |1-a.atSite k| ≤ c := abs_le.mpr
    ⟨by linarith [(a.le_upper k).trans ha.2],by linarith [ha.1.trans (a.lower_le k)]⟩
  apply hz.not_ge
  simpa only [h,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hbound

private theorem shiftedInside_holomorphic {a : Rates} {R : ℝ}
    (hC : RateContour a R sourceContour) {f : ℕ → Symbol 1} (N M m : ℕ)
    (hf : HolomorphicPrefix R f (m+1)) {z : ℂ} (hz : 1-z∈halfPlane R) :
    DifferentiableAt ℂ (shiftedInside a f N M m) z := by
  apply differentiableAt_pi.mpr
  intro i
  apply differentiableAt_pi.mpr
  intro j
  have hd := (insideMatrix_differentiableOn hC N M m hf
      (scalarBlockEquiv.symm i) (scalarBlockEquiv.symm j)).differentiableAt
    ((isOpen_halfPlane R).mem_nhds hz)
  have hs : DifferentiableAt ℂ (fun w : ℂ => 1-w) z := by fun_prop
  have hc : DifferentiableAt ℂ (fun w => insideMatrix a sourceContour f N M m (1-w)
      (scalarBlockEquiv.symm i) (scalarBlockEquiv.symm j)) z := hd.comp z hs
  have hh := (differentiableAt_const (c := (-1:ℂ)^N) (x := z)).fun_mul hc
  simpa only [shiftedInside, Matrix.smul_apply, scalarBlockMatrix_apply, smul_eq_mul] using hh

private theorem shiftedOutside_holomorphic {a : Rates} {c : ℝ} (ha : CoreBounds a c)
    (f : ℕ → Symbol 1) (N M m : ℕ) {z : ℂ} (hz : c<‖z‖) :
    DifferentiableAt ℂ (shiftedOutside a f N M m) z := by
  let U : Set ℂ := {w | c < ‖1-w‖}
  have hOpen : IsOpen U := isOpen_lt continuous_const (continuous_const.sub continuous_id).norm
  have hm : 1-z ∈ U := by simpa [U] using hz
  have hU (w : ℂ) (hw : w ∈ U) : ∀ b∈rateNodes a 0 (M+N), w≠b := by
    change c < ‖1-w‖ at hw
    simpa only [sub_sub_cancel] using no_shifted_rateNode ha (M+N) hw
  apply differentiableAt_pi.mpr
  intro i
  apply differentiableAt_pi.mpr
  intro j
  have hd := (outsideMatrix_differentiableOn a sourceContour f N M m hU
    (scalarBlockEquiv.symm i) (scalarBlockEquiv.symm j)).differentiableAt (hOpen.mem_nhds hm)
  have hs : DifferentiableAt ℂ (fun w : ℂ => 1-w) z := by fun_prop
  have hc : DifferentiableAt ℂ (fun w => outsideMatrix a sourceContour f N M m (1-w)
      (scalarBlockEquiv.symm i) (scalarBlockEquiv.symm j)) z := hd.comp z hs
  have hh := (differentiableAt_const (c := (-1:ℂ)^N) (x := z)).fun_mul hc
  simpa only [shiftedOutside, Matrix.smul_apply, scalarBlockMatrix_apply, smul_eq_mul] using hh

private theorem scalarBlockMatrix_jump (a : Rates) (f : ℕ → Symbol 1) (N M m : ℕ) (z : ℂ) :
    scalarBlockMatrix (jumpMatrix a f N M m z) =
      upper (symbolPrefix f (m+1) z 0 0 / p a (M+N) z) := by
  simp [jumpMatrix,upper,BlockToeplitzPolynomial.matrixWeight]

/-- The actual shifted finite scalar solution, holomorphic on the specified
continuation domains with the literal overlap jump and normalization. -/
theorem shiftedSolution_canonical {a : Rates} {R c η : ℝ} (ha : CoreBounds a c)
    (hC : RateContour a R sourceContour) (hcη : c<η)
    (hZ : ∀ z : ℂ, ‖z‖ < η⁻¹ → 1-z ∈ halfPlane R)
    {f : ℕ → Symbol 1} (N M m : ℕ) (hN : 0<N)
    (hf : HolomorphicPrefix R f (m+1)) (hG : (gram a sourceContour f N M m).det≠0) :
    ShiftedSolution a c η M N (fun z => symbolPrefix f (m+1) (1-z) 0 0)
      (shiftedInside a f N M m) (shiftedOutside a f N M m) := by
  refine ⟨fun z hz => shiftedInside_holomorphic hC N M m hf (hZ z hz),
     fun _ hz => shiftedOutside_holomorphic ha f N M m hz, ?_,
     shiftedOutside_normalized hC N M m hN hf hG⟩
  intro z hlo _
  unfold shiftedInside shiftedOutside
  rw [matrix_extension_jump a sourceContour f N M m (no_shifted_rateNode ha (M+N) (hcη.trans hlo)),
      map_mul,scalarBlockMatrix_jump,Matrix.smul_mul]

/-- Exact finite analytic input for the scalar schedule, using one radius,
one holomorphic half-plane and one contour for every positive N. -/
theorem source_shiftedSolution_data {A B : ℕ} {a : Rates} {c : ℝ}
    {α : Fin A → ℝ} {β : Fin B → ℝ} {H : Finset (Fin A)}
    (hc : 0≤c) (hc3 : c<1/3) (ha : CoreBounds a c)
    (h : PolynomialBounds c α β (Fin.elim0 : Fin 0 → ℝ) H)
    (m : ℕ) (order : Fin (m+2) ≃ Fin A ⊕ Fin B) :
    ∃ R η : ℝ, a.spread<R ∧ RateContour a R sourceContour ∧ c<η ∧ η<1-2*c ∧
      (∀ z : ℂ, ‖z‖<η⁻¹ → 1-z∈halfPlane R) ∧
      Factorization (fun z => discreteSymbol (sourceSteps α β order) 0 (m+2) (1-z))
        (plusFactor α β (Fin.elim0 : Fin 0 → ℝ) H) (minusFactor α H) η H.card ∧
      HolomorphicPrefix R (bridgeSymbols (sourceSteps α β order)) (m+1) ∧
      (∀ N, Positivity a sourceContour (bridgeSymbols (sourceSteps α β order)) N H.card m ∧
        IsProbabilityMeasure
          (law a sourceContour (bridgeSymbols (sourceSteps α β order)) N H.card m)) ∧
      ∀ N>0, ShiftedSolution a c η H.card N
        (fun z => discreteSymbol (sourceSteps α β order) 0 (m+2) (1-z))
        (shiftedInside a (bridgeSymbols (sourceSteps α β order)) N H.card m)
        (shiftedOutside a (bridgeSymbols (sourceSteps α β order)) N H.card m) := by
  obtain ⟨R,η,hR,hC,hcη,hη,hZ,hFac,hf,hp⟩ := source_factorization_data hc hc3 ha h m order
  refine ⟨R,η,hR,hC,hcη,hη,hZ,hFac,hf,hp,?_⟩
  intro N hN
  have he := shiftedSolution_canonical ha hC hcη hZ N H.card m hN hf (gram_det_ne_zero (hp N).1)
  simpa only [← intervalSymbol_zero_start,intervalSymbol_bridgeSymbols,scalarSymbol] using he

end InhomogeneousModels.BridgeScalar
