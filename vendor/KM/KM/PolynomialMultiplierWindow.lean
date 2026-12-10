module

public import KM.PolynomialMultiplierGram
public import KM.CountableExtendedKernel

/-! Actual finite-window padded data for a polynomial times heat. The
coefficient moments give the true limiting Gram and its normalization.
The zero-extended finite extended kernels converge at every fixed pair of
sites. Permanent dummy sites are retained only in the finite ensemble. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Polynomial Filter
open scoped BigOperators Matrix Topology
namespace KM.PolynomialMultiplierTransfers
open SpectralCoefficients FiniteAlternatingEnsemble FiniteTransferPropagation WeightedTransferBounds
open CountableBackwardPropagation HistoryStabilization DetStructures.EynardMehta
open VirtualPolynomialBasis PropagatedPolynomialBasis

/-- Exact augmented terminal entries. Real columns use the polynomial
multiplier, while permanent dummy columns are literal unit columns. -/
def terminalEntry (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ)
    (p : Polynomial ℝ) (B m : ℕ) {Q : ℕ} (a : Fin (B+Q)) (j : ℕ) : ℝ :=
  if j < m then
    if a.val < B then terminalMoment E dual t p j a.val else 0
  else if a.val = B + (j-m) then 1 else 0

/-- The actual padded terminal matrix with the top parity of this prefix. -/
def finiteTerminal (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ)
    (n d B Q : ℕ) : Matrix (Fin (B+Q)) (Fin d) ℝ :=
  fun a j => terminalEntry E (parity (d-1)) t p B (n+1) a j.val

/-- The actual finite inverse-Gram input, in insertion order. -/
def finiteGram (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ)
    (n d B Q : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  virtualBasis (phi E.rates B Q) (injection B Q) d * finiteTerminal E t p n d B Q

/-- The ordered truncation of the plain coefficient-moment pairing. -/
def finitePairing (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ)
    (p : Polynomial ℝ) (B j b : ℕ) : ℝ :=
  ∑ k : Fin B, terminalMoment E dual t p b k.val * (Q E.rates dual k.val).coeff j

theorem finitePairing_tendsto (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (j b : ℕ) :
    Tendsto (fun B => finitePairing E dual t p B j b) atTop
      (𝓝 (if b ≤ j then multiplierCoeff t p (j-b) else 0)) := by
  simpa only [finitePairing, ← Fin.sum_univ_eq_sum_range, multiplierCoeff_shift] using
    (terminalMoment_coeff_hasSum E dual t ht p j b).tendsto_sum_nat

private theorem realRow_dot_terminalEntry (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (p : Polynomial ℝ) (B Q m c j : ℕ) :
    (∑ a : Fin (B+Q), realRow Q (coefficientRow E.rates dual B c) a *
      terminalEntry E dual t p B m a j) =
      if j < m then finitePairing E dual t p B c j else 0 := by
  rw [Fin.sum_univ_add]
  by_cases hj : j < m
  · simp [terminalEntry, hj, realRow, coefficientRow, finitePairing, mul_comm]
  · have he (a : Fin B) : a.val ≠ B + (j-m) := by have := a.isLt; omega
    simp [terminalEntry, hj, realRow, he]

private theorem dummyRow_dot_terminalEntry (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (p : Polynomial ℝ) (B Q m j : ℕ) (q : Fin Q) :
    (∑ a : Fin (B+Q), dummyRow B q a * terminalEntry E dual t p B m a j) =
      if j < m then 0 else if q.val = j-m then 1 else 0 := by
  simp only [dummyRow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  simp [terminalEntry]

private theorem parity_original_top (n : ℕ) : parity (2*n+1-1) = false := by
  simp [parity]

private theorem parity_dual_top (n : ℕ) : parity (2*n+2-1) = true := by
  simp [parity]

theorem originalGram_eq_pairing (E : BoundedPaths.Environment) (t : ℝ)
    (p : Polynomial ℝ) (n B Q : ℕ) (hQ : 2*n+1 ≤ Q) :
    finiteGram E t p n (2*n+1) B Q =
      ActualGramLimit.gramFromPairing E n (2*n+1) (finitePairing E false t p B) := by
  ext i j
  rw [finiteGram, Matrix.mul_apply]
  simp only [finiteTerminal, parity_original_top]
  by_cases hi : i.val%2 = 0
  · simp_rw [original_row_even E.positive E.halfLine B Q n i hi, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, realRow_dot_terminalEntry]
    by_cases hj : j.val < n+1 <;> simp [ActualGramLimit.gramFromPairing, hi, hj, mul_assoc]
  · have hi' : i.val%2 = 1 := by omega
    rw [original_row_odd E.positive E.halfLine B Q n (by omega) i hi', dummyRow_dot_terminalEntry]
    simp [ActualGramLimit.gramFromPairing, hi]

theorem dualGram_eq_pairing (E : BoundedPaths.Environment) (t : ℝ)
    (p : Polynomial ℝ) (n B Q : ℕ) (hQ : 2*n+2 ≤ Q) :
    finiteGram E t p n (2*n+2) B Q =
      ActualGramLimit.gramFromPairing E n (2*n+2) (finitePairing E true t p B) := by
  ext i j
  rw [finiteGram, Matrix.mul_apply]
  simp only [finiteTerminal, parity_dual_top]
  by_cases hi : i.val%2 = 0
  · simp_rw [dual_row_even E.positive E.halfLine B Q n i hi, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, realRow_dot_terminalEntry]
    by_cases hj : j.val < n+1 <;> simp [ActualGramLimit.gramFromPairing, hi, hj, mul_assoc]
  · have hi' : i.val%2 = 1 := by omega
    rw [dual_row_odd E.positive E.halfLine B Q n (by omega) i hi', dummyRow_dot_terminalEntry]
    simp [ActualGramLimit.gramFromPairing, hi]

theorem pairingGram_tendsto (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ)
    (ht : 0 ≤ t) (p : Polynomial ℝ) (n d : ℕ) :
    Tendsto (fun B => ActualGramLimit.gramFromPairing E n d (finitePairing E dual t p B))
      atTop (𝓝 (multiplierGram E t p n d)) := by
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  by_cases hi : i.val%2 = 0
  · by_cases hj : j.val < n+1
    · simpa only [ActualGramLimit.gramFromPairing, multiplierGram, hi, hj, ite_true] using
        (finitePairing_tendsto E dual t ht p (n-i.val/2) j.val).const_mul
          ((-1 : ℝ)^(i.val/2)*E.rates.birth 0^(n-i.val/2))
    · simp only [ActualGramLimit.gramFromPairing, multiplierGram, hi, hj, ite_true, ite_false]
      exact tendsto_const_nhds
  · simp only [ActualGramLimit.gramFromPairing, multiplierGram, hi, ite_false]
    exact tendsto_const_nhds

/-- The exact two physical prefix depths both have the same canonical
coefficient pairings and scaling as their limit. -/
theorem finiteGram_tendsto (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (n d Q : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (hQ : d ≤ Q) :
    Tendsto (fun B => finiteGram E t p n d B Q) atTop (𝓝 (multiplierGram E t p n d)) := by
  have hd : d = 2*n+1 ∨ d = 2*n+2 := by omega
  rcases hd with hd | hd
  · subst d
    simp_rw [originalGram_eq_pairing E t p n _ Q hQ]
    exact pairingGram_tendsto E false t ht p n _
  · subst d
    simp_rw [dualGram_eq_pairing E t p n _ Q hQ]
    exact pairingGram_tendsto E true t ht p n _

theorem finiteGram_det_tendsto (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (n d Q : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (hQ : d ≤ Q) :
    Tendsto (fun B => (finiteGram E t p n d B Q).det) atTop
      (𝓝 (PackedPolynomial.scalar E.rates (n+1) * p.eval 0^(n+1))) := by
  rw [← multiplierGram_det E t p n d hlo hhi]
  exact continuous_id.matrix_det.continuousAt.tendsto.comp
    (finiteGram_tendsto E t ht p n d Q hlo hhi hQ)

theorem eventually_finiteGram_det_ne_zero (E : BoundedPaths.Environment) (t : ℝ)
    (ht : 0 ≤ t) (p : Polynomial ℝ) (hp : p.eval 0 ≠ 0)
    (n d Q : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (hQ : d ≤ Q) :
    ∀ᶠ B : ℕ in atTop, (finiteGram E t p n d B Q).det ≠ 0 := by
  exact (finiteGram_det_tendsto E t ht p n d Q hlo hhi hQ).eventually
    (eventually_ne_nhds (mul_ne_zero (PackedSpectralLaw.scalar_ne_zero E (n+1))
      (pow_ne_zero _ hp)))

theorem finiteGram_inverse_tendsto (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (hp : p.eval 0 ≠ 0)
    (n d Q : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (hQ : d ≤ Q) :
    Tendsto (fun B => (finiteGram E t p n d B Q)⁻¹) atTop
      (𝓝 (multiplierGram E t p n d)⁻¹) := by
  apply (continuousAt_matrix_inv _ ?_).tendsto.comp
    (finiteGram_tendsto E t ht p n d Q hlo hhi hQ)
  simpa only [Ring.inverse_eq_inv'] using
    continuousAt_inv₀ (multiplierGram_det_ne_zero E t p hp n d hlo hhi)

end KM.PolynomialMultiplierTransfers
