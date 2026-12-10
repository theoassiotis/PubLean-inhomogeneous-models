module

public import KM.CountableBackwardPropagation
public import KM.ElementaryGramLimit
public import KM.HistoryStabilization
public import KM.CountableGibbsCorrelations
public import KM.VirtualKernelExpansion
public import KM.PaddedTransferKernel

                                                                             
                                                                          
                                                                         
                                                                    
                                                                        
                                                                          
                                                                           
                                                                
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Polynomial Filter
open scoped BigOperators Topology Matrix ENNReal
namespace KM.CountableExtendedKernel
open FiniteAlternatingEnsemble FiniteTransferPropagation CountableBackwardPropagation
open ElementaryGramLimit HistoryStabilization CountableGibbsCorrelations

/-- Actual limiting terminal propagation from a physical prefix site. The
permanent dummy terminal columns vanish at physical observations. -/
def terminalPropagation (E : BoundedPaths.Environment) (t : ℝ) (n d : ℕ)
    (z : Fin d × ℕ) (i : Fin d) : ℝ :=
  if i.val < n+1 then backward E z.1.val (d-1-z.1.val) t (X^i.val) z.2 else 0

/-- Finite-window version of that literal terminal propagation. -/
def finiteTerminalPropagation (E : BoundedPaths.Environment) (t : ℝ) (n d B : ℕ)
    (z : Fin d × ℕ) (i : Fin d) : ℝ :=
  if i.val < n+1 then finiteBackward E B z.1.val (d-1-z.1.val) t (X^i.val) z.2 else 0

/-- The actual countable extended kernel on a fixed prefix. The row measure,
backward length, elementary inverse Gram and insertion-order history retain
all source signs and both alternating parities. -/
def prefixKernel (E : BoundedPaths.Environment) (t : ℝ) (n d : ℕ)
    (z w : Fin d × ℕ) : ℝ :=
  (if z=w then 1 else 0) -
    (if z.1.val ≤ w.1.val then natProduct E.rates z.1.val (w.1.val-z.1.val) z.2 w.2 else 0) +
      ∑ i : Fin d, ∑ j : Fin d, terminalPropagation E t n d z i *
        (elementaryGram E t n d)⁻¹ i j * history E.rates w.1.val j.val w.2

/-- Algebraic finite-window expansion with the actual finite inverse Gram
as its matrix argument. The fixed-endpoint propagation/history have already
stabilized when this expansion is compared to an observed finite kernel. -/
def finitePrefixExpansion (E : BoundedPaths.Environment) (t : ℝ) (n d B : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) (z w : Fin d × ℕ) : ℝ :=
  (if z=w then 1 else 0) -
    (if z.1.val ≤ w.1.val then natProduct E.rates z.1.val (w.1.val-z.1.val) z.2 w.2 else 0) +
      ∑ i : Fin d, ∑ j : Fin d, finiteTerminalPropagation E t n d B z i *
        A i j * history E.rates w.1.val j.val w.2

theorem finiteTerminalPropagation_tendsto (E : BoundedPaths.Environment) (t : ℝ)
    (ht : 0 ≤ t) (n d : ℕ) (z : Fin d × ℕ) (i : Fin d) :
    Tendsto (fun B => finiteTerminalPropagation E t n d B z i) atTop
      (𝓝 (terminalPropagation E t n d z i)) := by
  by_cases hi : i.val < n+1
  · simp only [finiteTerminalPropagation, terminalPropagation, hi, ite_true]
    exact finiteBackward_tendsto E _ _ t ht _ _
  · simp only [finiteTerminalPropagation, terminalPropagation, hi, ite_false]
    exact tendsto_const_nhds

/-- Transparent finite-sum convergence adapter. The final applications use
the already proved actual original/dual inverse-Gram limits. -/
theorem finitePrefixExpansion_tendsto (E : BoundedPaths.Environment) (t : ℝ)
    (ht : 0 ≤ t) (n d : ℕ) (A : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hA : Tendsto A atTop (𝓝 (elementaryGram E t n d)⁻¹)) (z w : Fin d × ℕ) :
    Tendsto (fun B => finitePrefixExpansion E t n d B (A B) z w) atTop
      (𝓝 (prefixKernel E t n d z w)) := by
  apply Tendsto.const_add
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact ((finiteTerminalPropagation_tendsto E t ht n d z i).mul
    ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hA i)) j)).mul_const _

open DetStructures.EynardMehta

/-- Exact algebraic observation expansion of the actual virtual kernel.
The terminal dictionary is transparent and supplied below for both actual
terminal matrices; no correlation or convergence identity is an input. -/
theorem virtualKernel_expansion (E : BoundedPaths.Environment) (t : ℝ)
    (n d B Q : ℕ) (hQ : d ≤ Q) (Ψ : Matrix (Fin (B+Q)) (Fin d) ℝ)
    (hRV : ∀ (l : Fin d) (x : Fin B) (i : Fin d),
      (((1-blockTransfer (N := d) (phi E.rates B Q))⁻¹) * blockTerminal Ψ)
        (l, Fin.castAdd Q x) i = finiteTerminalPropagation E t n d B (l,x.val) i)
    (z w : Fin d × Fin B) :
    virtualKernel (phi E.rates B Q) (injection B Q) Ψ
      (realTestPoint z) (realTestPoint w) =
      finitePrefixExpansion E t n d B
        (virtualBasis (phi E.rates B Q) (injection B Q) d * Ψ)⁻¹ (z.1,z.2.val) (w.1,w.2.val) := by
  rw [VirtualKernelExpansion.virtualKernel_apply]
  simp only [realTestPoint]
  simp_rw [hRV, PaddedTransferKernel.resolvent_real, finiteproduct_eq_natProduct,
    blockHistory_real_entry E.positive E.halfLine d B Q hQ]
  simp only [finitePrefixExpansion, Prod.mk.injEq, Fin.ext_iff, Fin.val_castAdd]

/-- Literal actual original finite kernel at physical observation sites. -/
theorem originalKernel_expansion (E : BoundedPaths.Environment) (t : ℝ)
    (B Q n : ℕ) (hQ : 2*n+1 ≤ Q) (z w : Fin (2*n+1) × Fin B) :
    originalKernel E t B Q n (realTestPoint z) (realTestPoint w) =
      finitePrefixExpansion E t n (2*n+1) B (originalGram E t B Q n)⁻¹
        (z.1,z.2.val) (w.1,w.2.val) := by
  apply virtualKernel_expansion E t n (2*n+1) B Q hQ (originalTerminal E t B Q n)
  intro l x i
  simpa only [finiteTerminalPropagation, Nat.add_sub_cancel] using
    PaddedTransferKernel.original_resolvent_terminal E t B Q n l x i

theorem dualKernel_expansion (E : BoundedPaths.Environment) (t : ℝ)
    (B Q n : ℕ) (hQ : 2*n+2 ≤ Q) (z w : Fin (2*n+2) × Fin B) :
    dualKernel E t B Q n (realTestPoint z) (realTestPoint w) =
      finitePrefixExpansion E t n (2*n+2) B (dualGram E t B Q n)⁻¹
        (z.1,z.2.val) (w.1,w.2.val) := by
  apply virtualKernel_expansion E t n (2*n+2) B Q hQ (dualTerminal E t B Q n)
  intro l x i
  simpa only [finiteTerminalPropagation, show 2*n+2-1=2*n+1 by omega] using
    PaddedTransferKernel.dual_resolvent_terminal E t B Q n l x i

/-- Every actual zero-extended original finite inverse-Gram kernel entry
converges to the explicit countable fixed-prefix kernel. -/
theorem originalCutoffKernel_tendsto (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (Q n : ℕ) (hQ : 2*n+1 ≤ Q) (z w : Fin (2*n+1) × ℕ) :
    Tendsto (fun B => originalCutoffKernel E t B Q n z w) atTop
      (𝓝 (prefixKernel E t n (2*n+1) z w)) := by
  apply (tendsto_congr' (f₂ := fun B => finitePrefixExpansion E t n (2*n+1) B
    (originalGram E t B Q n)⁻¹ z w) ?_).2
      (finitePrefixExpansion_tendsto E t ht n (2*n+1) _
        (original_inverse_tendsto E n t ht Q hQ) z w)
  filter_upwards [eventually_ge_atTop (max z.2 w.2 + 1)] with B hB
  have hz : z.2 < B := by omega
  have hw : w.2 < B := by omega
  rw [originalCutoffKernel_bounded E t B Q n z w hz hw,
    originalKernel_expansion E t B Q n hQ]

theorem dualCutoffKernel_tendsto (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (Q n : ℕ) (hQ : 2*n+2 ≤ Q) (z w : Fin (2*n+2) × ℕ) :
    Tendsto (fun B => dualCutoffKernel E t B Q n z w) atTop
      (𝓝 (prefixKernel E t n (2*n+2) z w)) := by
  apply (tendsto_congr' (f₂ := fun B => finitePrefixExpansion E t n (2*n+2) B
    (dualGram E t B Q n)⁻¹ z w) ?_).2
      (finitePrefixExpansion_tendsto E t ht n (2*n+2) _
        (dual_inverse_tendsto E n t ht Q hQ) z w)
  filter_upwards [eventually_ge_atTop (max z.2 w.2 + 1)] with B hB
  have hz : z.2 < B := by omega
  have hw : w.2 < B := by omega
  rw [dualCutoffKernel_bounded E t B Q n z w hz hw,
    dualKernel_expansion E t B Q n hQ]

theorem original_prefixGram_det (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (elementaryGram E t n (2*n+1)).det = PackedPolynomial.scalar E.rates (n+1) := by
  rw [← coefficientMomentGram_eq E false t ht]
  exact ActualGramLimit.original_limit_det E n t ht

theorem dual_prefixGram_det (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (elementaryGram E t n (2*n+2)).det = PackedPolynomial.scalar E.rates (n+1) := by
  rw [← coefficientMomentGram_eq E true t ht]
  exact ActualGramLimit.dual_limit_det E n t ht

theorem original_prefixGram_det_ne_zero (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (elementaryGram E t n (2*n+1)).det ≠ 0 := by
  rw [original_prefixGram_det E t ht n]
  exact PackedSpectralLaw.scalar_ne_zero E (n+1)

theorem dual_prefixGram_det_ne_zero (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (elementaryGram E t n (2*n+2)).det ≠ 0 := by
  rw [dual_prefixGram_det E t ht n]
  exact PackedSpectralLaw.scalar_ne_zero E (n+1)

/-- Determinants of actual finite-window kernels converge to the determinant
of the actual countable original-prefix kernel. -/
theorem original_determinant_tendsto (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (Q n : ℕ) (hQ : 2*n+1 ≤ Q) {k : ℕ} (z : Fin k → Fin (2*n+1) × ℕ) :
    Tendsto (fun B => (Matrix.of fun i j : Fin k => originalCutoffKernel E t B Q n (z i) (z j)).det)
      atTop (𝓝 (Matrix.of fun i j : Fin k => prefixKernel E t n (2*n+1) (z i) (z j)).det) := by
  have hm : Tendsto (fun B => Matrix.of fun i j : Fin k => originalCutoffKernel E t B Q n (z i) (z j))
      atTop (𝓝 (Matrix.of fun i j : Fin k => prefixKernel E t n (2*n+1) (z i) (z j))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => originalCutoffKernel_tendsto E t ht Q n hQ _ _
  exact continuous_id.matrix_det.continuousAt.tendsto.comp hm

theorem dual_determinant_tendsto (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (Q n : ℕ) (hQ : 2*n+2 ≤ Q) {k : ℕ} (z : Fin k → Fin (2*n+2) × ℕ) :
    Tendsto (fun B => (Matrix.of fun i j : Fin k => dualCutoffKernel E t B Q n (z i) (z j)).det)
      atTop (𝓝 (Matrix.of fun i j : Fin k => prefixKernel E t n (2*n+2) (z i) (z j)).det) := by
  have hm : Tendsto (fun B => Matrix.of fun i j : Fin k => dualCutoffKernel E t B Q n (z i) (z j))
      atTop (𝓝 (Matrix.of fun i j : Fin k => prefixKernel E t n (2*n+2) (z i) (z j))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => dualCutoffKernel_tendsto E t ht Q n hQ _ _
  exact continuous_id.matrix_det.continuousAt.tendsto.comp hm

/-- All mixed-level correlations on each fixed original prefix are
 determinants of the explicitly constructed countable prefix kernel. -/
theorem original_correlations (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (n : ℕ) {k : ℕ} (z : Fin k → Fin (2*n+1) × ℕ) (hz : Function.Injective z) :
    (CanonicalGibbsLaw.originalMeasure E n t ht).real (inclusionEventNat z) =
      (Matrix.of fun i j : Fin k => prefixKernel E t n (2*n+1) (z i) (z j)).det :=
  tendsto_nhds_unique (original_determinants_tendsto E n t ht (2*n+1) le_rfl z hz)
    (original_determinant_tendsto E t ht (2*n+1) n le_rfl z)

theorem dual_correlations (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (n : ℕ) {k : ℕ} (z : Fin k → Fin (2*n+2) × ℕ) (hz : Function.Injective z) :
    (CanonicalGibbsLaw.dualMeasure E n t ht).real (inclusionEventNat z) =
      (Matrix.of fun i j : Fin k => prefixKernel E t n (2*n+2) (z i) (z j)).det :=
  tendsto_nhds_unique (dual_determinants_tendsto E n t ht (2*n+2) le_rfl z hz)
    (dual_determinant_tendsto E t ht (2*n+2) n le_rfl z)

/-- Actual infinite packed-process mixed correlations observed in a fixed
odd-depth prefix. The kernel is explicitly allowed to depend on that prefix. -/
theorem original_process_correlations (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (n : ℕ) {k : ℕ} (z : Fin k → Fin (2*n+1) × ℕ) (hz : Function.Injective z) :
    (InfiniteAlternating.fixedTimeLaw E t).real
      {a | ∀ i, Occupied a (Level.ofHeight (z i).1.val, (z i).2)} =
      (Matrix.of fun i j : Fin k => prefixKernel E t n (2*n+1) (z i) (z j)).det := by
  change (InfiniteAlternating.fixedTimeLaw E t).real (infiniteInclusionEvent z) = _
  rw [infinite_original_inclusion E n t ht z]
  exact original_correlations E t ht n z hz

theorem dual_process_correlations (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (n : ℕ) {k : ℕ} (z : Fin k → Fin (2*n+2) × ℕ) (hz : Function.Injective z) :
    (InfiniteAlternating.fixedTimeLaw E t).real
      {a | ∀ i, Occupied a (Level.ofHeight (z i).1.val, (z i).2)} =
      (Matrix.of fun i j : Fin k => prefixKernel E t n (2*n+2) (z i) (z j)).det := by
  change (InfiniteAlternating.fixedTimeLaw E t).real (infiniteInclusionEvent z) = _
  rw [infinite_dual_inclusion E n t ht z]
  exact dual_correlations E t ht n z hz

#print axioms finitePrefixExpansion_tendsto
#print axioms originalKernel_expansion
#print axioms dualKernel_expansion
#print axioms originalCutoffKernel_tendsto
#print axioms dualCutoffKernel_tendsto
#print axioms original_prefixGram_det_ne_zero
#print axioms dual_prefixGram_det_ne_zero
#print axioms original_correlations
#print axioms dual_correlations
#print axioms original_process_correlations
#print axioms dual_process_correlations
end KM.CountableExtendedKernel
