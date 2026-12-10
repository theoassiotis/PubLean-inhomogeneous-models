module

public import KM.PolynomialMultiplierWindow

/-! Extended kernels on actual finite padded windows and their limits at
all physical sites of each fixed prefix. The multiplier can have roots on
the spectral support. Its value at zero alone controls the limiting Gram's
invertibility. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Polynomial Filter
open scoped BigOperators Matrix Topology
namespace KM.PolynomialMultiplierTransfers
open FiniteAlternatingEnsemble FiniteTransferPropagation WeightedTransferBounds
open CountableBackwardPropagation HistoryStabilization DetStructures.EynardMehta

/-- Actual countable propagated terminal column. Dummy terms vanish at
physical observations. -/
def terminalPropagation (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ)
    (n d : ℕ) (z : Fin d × ℕ) (i : Fin d) : ℝ :=
  if i.val < n+1 then backward E z.1.val (d-1-z.1.val) t (X^i.val*p) z.2 else 0

/-- The physical-site column of the actual finite-window resolvent. -/
def finiteTerminalPropagation (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ)
    (n d B : ℕ) (z : Fin d × ℕ) (i : Fin d) : ℝ :=
  if i.val < n+1 then finiteBackward E B z.1.val (d-1-z.1.val) t (X^i.val*p) z.2 else 0

/-- The limiting extended kernel before changing to the paper's level gauge. -/
def prefixKernel (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ) (n d : ℕ)
    (z w : Fin d × ℕ) : ℝ :=
  (if z=w then 1 else 0) -
    (if z.1.val ≤ w.1.val then natProduct E.rates z.1.val (w.1.val-z.1.val) z.2 w.2 else 0) +
    ∑ i : Fin d, ∑ j : Fin d, terminalPropagation E t p n d z i *
      (multiplierGram E t p n d)⁻¹ i j * history E.rates w.1.val j.val w.2

private def finiteExpansion (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ)
    (n d B : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (z w : Fin d × ℕ) : ℝ :=
  (if z=w then 1 else 0) -
    (if z.1.val ≤ w.1.val then natProduct E.rates z.1.val (w.1.val-z.1.val) z.2 w.2 else 0) +
    ∑ i : Fin d, ∑ j : Fin d, finiteTerminalPropagation E t p n d B z i *
      A i j * history E.rates w.1.val j.val w.2

theorem finiteTerminalPropagation_tendsto (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (n d : ℕ) (z : Fin d × ℕ) (i : Fin d) :
    Tendsto (fun B => finiteTerminalPropagation E t p n d B z i) atTop
      (𝓝 (terminalPropagation E t p n d z i)) := by
  by_cases hi : i.val < n+1
  · simpa only [finiteTerminalPropagation, terminalPropagation, hi, ite_true] using
      finiteBackward_column_tendsto E z.1.val (d-1-z.1.val) t ht p i.val z.2
  · simp only [finiteTerminalPropagation, terminalPropagation, hi, ite_false]
    exact tendsto_const_nhds

private theorem finiteExpansion_tendsto (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (n d : ℕ) (A : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hA : Tendsto A atTop (𝓝 (multiplierGram E t p n d)⁻¹)) (z w : Fin d × ℕ) :
    Tendsto (fun B => finiteExpansion E t p n d B (A B) z w) atTop
      (𝓝 (prefixKernel E t p n d z w)) := by
  apply Tendsto.const_add
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact ((finiteTerminalPropagation_tendsto E t ht p n d z i).mul
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hA i) j)).mul_const _

private theorem resolvent_terminal (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ)
    (n d B Q : ℕ) (hd : 0 < d) (l : Fin d) (x : Fin B) (j : Fin d) :
    (((1 - blockTransfer (N := d) (phi E.rates B Q))⁻¹) *
      blockTerminal (finiteTerminal E t p n d B Q)) (l, Fin.castAdd Q x) j =
      finiteTerminalPropagation E t p n d B (l,x.val) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  let k : Fin d := ⟨d-1, by omega⟩
  have hk : k.val+1 = d := by dsimp [k]; omega
  rw [Finset.sum_eq_single k]
  · simp only [blockTerminal, hk, ite_true]
    rw [Fin.sum_univ_add]
    simp_rw [PaddedTransferKernel.resolvent_real, PaddedTransferKernel.resolvent_real_dummy]
    have hl : l.val ≤ k.val := by have := l.isLt; dsimp [k]; omega
    simp only [hl, ite_true, zero_mul, Finset.sum_const_zero, add_zero]
    by_cases hj : j.val < n+1
    · simp only [finiteTerminal, terminalEntry, hj, ite_true, Fin.val_castAdd, Fin.isLt,
        finiteTerminalPropagation, finiteBackward, dite_true, terminalMoment, k,
        show l.val + (d-1-l.val) = d-1 by have := l.isLt; omega]
    · have hn (b : Fin B) : b.val ≠ B + (j.val-(n+1)) := by have := b.isLt; omega
      simp [finiteTerminal, terminalEntry, finiteTerminalPropagation, hj, hn]
  · intro a _ ha
    have hn : a.val+1 ≠ d := by
      intro he
      apply ha
      apply Fin.ext
      dsimp [k]
      omega
    simp [blockTerminal, hn]
  · simp

/-- Literal actual finite-window inverse-Gram kernel, restricted to sites
in a physical observation window only at the subsequent evaluation. -/
def finiteKernel (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ) (n d B Q : ℕ) :=
  virtualKernel (phi E.rates B Q) (injection B Q) (finiteTerminal E t p n d B Q)

private theorem finiteKernel_expansion (E : BoundedPaths.Environment) (t : ℝ)
    (p : Polynomial ℝ) (n d B Q : ℕ) (hd : 0 < d) (hQ : d ≤ Q) (z w : Fin d × Fin B) :
    finiteKernel E t p n d B Q (realTestPoint (Q := Q) z) (realTestPoint (Q := Q) w) =
      finiteExpansion E t p n d B (finiteGram E t p n d B Q)⁻¹
        (z.1,z.2.val) (w.1,w.2.val) := by
  rw [finiteKernel, VirtualKernelExpansion.virtualKernel_apply]
  simp only [realTestPoint]
  simp_rw [resolvent_terminal E t p n d B Q hd, PaddedTransferKernel.resolvent_real,
    finiteproduct_eq_natProduct, blockHistory_real_entry E.positive E.halfLine d B Q hQ]
  simp only [finiteExpansion, finiteGram, Prod.mk.injEq, Fin.ext_iff, Fin.val_castAdd]

/-- The finite kernel zero-extended to all physical sites. -/
def cutoffKernel (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ)
    (n d B Q : ℕ) (z w : Fin d × ℕ) : ℝ :=
  if hz : z.2 < B then if hw : w.2 < B then
    finiteKernel E t p n d B Q
      (realTestPoint (Q := Q) (z.1, ⟨z.2,hz⟩)) (realTestPoint (Q := Q) (w.1, ⟨w.2,hw⟩))
  else 0 else 0

theorem cutoffKernel_tendsto (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (hp : p.eval 0 ≠ 0)
    (n d Q : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (hQ : d ≤ Q)
    (z w : Fin d × ℕ) :
    Tendsto (fun B => cutoffKernel E t p n d B Q z w) atTop
      (𝓝 (prefixKernel E t p n d z w)) := by
  apply (tendsto_congr' (f₂ := fun B => finiteExpansion E t p n d B
      (finiteGram E t p n d B Q)⁻¹ z w) ?_).2
    (finiteExpansion_tendsto E t ht p n d _
      (finiteGram_inverse_tendsto E t ht p hp n d Q hlo hhi hQ) z w)
  filter_upwards [eventually_ge_atTop (max z.2 w.2 + 1)] with B hB
  have hz : z.2 < B := by omega
  have hw : w.2 < B := by omega
  simp only [cutoffKernel, dite_eq_left hz, dite_eq_left hw]
  exact finiteKernel_expansion E t p n d B Q (by omega) hQ _ _

/-- The actual finite-window correlation determinants converge at every
fixed finite family of physical observations. -/
theorem cutoffKernel_det_tendsto (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (hp : p.eval 0 ≠ 0)
    (n d Q : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (hQ : d ≤ Q)
    {k : ℕ} (z : Fin k → Fin d × ℕ) :
    Tendsto (fun B => (Matrix.of fun i j : Fin k => cutoffKernel E t p n d B Q (z i) (z j)).det)
      atTop (𝓝 (Matrix.of fun i j : Fin k => prefixKernel E t p n d (z i) (z j)).det) := by
  apply continuous_id.matrix_det.continuousAt.tendsto.comp
  exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
    cutoffKernel_tendsto E t ht p hp n d Q hlo hhi hQ (z i) (z j)

end KM.PolynomialMultiplierTransfers
