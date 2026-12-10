module

public import KM.FiniteGibbsCorrelations
public import KM.GibbsWindowExhaustion
public import KM.PropagatedPolynomialBasis
public import KM.SpectralCoefficients
public import Mathlib.Topology.Instances.Matrix

                                                                            
                                                                          
                                                                              
                                                          

                                                               
                                                                         
                                                                         
                                                                        
                                                                       
                                                                          
                                                                        
                                                                       
                                                                         
@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter
open scoped BigOperators Topology Matrix
namespace KM.ActualGramLimit
open FiniteAlternatingEnsemble FiniteGibbsCorrelations SpectralCoefficients

                                                                      
theorem original_det_tendsto (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (Q : ℕ) (hQ : 2 * n + 1 ≤ Q) :
    Tendsto (fun B => (originalGram E t B Q n).det) atTop
      (𝓝 (PackedPolynomial.scalar E.rates (n + 1))) := by
  simp_rw [originalGram_det E n t ht _ Q hQ]
  simpa only [mul_one] using
    (GibbsWindowExhaustion.originalWindowMass_tendsto_one E n t ht).const_mul
      (PackedPolynomial.scalar E.rates (n + 1))

                                                                    
theorem dual_det_tendsto (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (Q : ℕ) (hQ : 2 * n + 2 ≤ Q) :
    Tendsto (fun B => (dualGram E t B Q n).det) atTop
      (𝓝 (PackedPolynomial.scalar E.rates (n + 1))) := by
  simp_rw [dualGram_det E n t ht _ Q hQ]
  simpa only [mul_one] using
    (GibbsWindowExhaustion.dualWindowMass_tendsto_one E n t ht).const_mul
      (PackedPolynomial.scalar E.rates (n + 1))

/-- The top Taylor coefficient in the exponential convolution has coefficient one. -/
theorem dualCoeff_split (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ)
    (j k : ℕ) :
    dualCoeff E dual t j k = (Q E.rates dual k).coeff j +
      ∑ l ∈ Finset.range j, t ^ (j - l) / ((j - l).factorial : ℝ) *
        (Q E.rates dual k).coeff l := by
  rw [dualCoeff, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  ring

/-- Plain polynomial coefficients also give genuinely summable spectral
moment products. This follows by finite triangular elimination from the
proved exponential-coefficient identity, rather than assuming convergence. -/
theorem moment_coeff_summable (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (j : ℕ) :
    Summable (fun k => moment E dual t p k * (Q E.rates dual k).coeff j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hs : Summable (fun k => ∑ l ∈ Finset.range j,
        t ^ (j - l) / ((j - l).factorial : ℝ) *
          (moment E dual t p k * (Q E.rates dual k).coeff l)) := by
      exact summable_sum fun l hl => (ih l (Finset.mem_range.mp hl)).mul_left _
    have hd := (moment_dualCoeff_hasSum E dual t ht p j).summable
    convert hd.sub hs using 1
    ext k
    rw [dualCoeff_split, mul_add, Finset.mul_sum]
    have he : (∑ l ∈ Finset.range j, moment E dual t p k *
        (t ^ (j - l) / ((j - l).factorial : ℝ) * (Q E.rates dual k).coeff l)) =
        ∑ l ∈ Finset.range j, t ^ (j - l) / ((j - l).factorial : ℝ) *
          (moment E dual t p k * (Q E.rates dual k).coeff l) := by
      apply Finset.sum_congr rfl
      intro l hl
      ring
    rw [he]
    ring

/-- The concrete infinite coefficient-moment pairing. -/
def coefficientMoment (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ)
    (j b : ℕ) : ℝ :=
  ∑' k, moment E dual t (X ^ b) k * (Q E.rates dual k).coeff j

theorem coefficientMoment_hasSum (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (j b : ℕ) :
    HasSum (fun k => moment E dual t (X ^ b) k * (Q E.rates dual k).coeff j)
      (coefficientMoment E dual t j b) :=
  (moment_coeff_summable E dual t ht (X ^ b) j).hasSum

/-- Ordered finite-site approximations to the plain coefficient-moment pairing. -/
def finiteCoefficientMoment (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ)
    (B j b : ℕ) : ℝ :=
  ∑ k : Fin B, moment E dual t (X ^ b) k.val * (Q E.rates dual k.val).coeff j

theorem finiteCoefficientMoment_tendsto (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (j b : ℕ) :
    Tendsto (fun B => finiteCoefficientMoment E dual t B j b) atTop
      (𝓝 (coefficientMoment E dual t j b)) := by
  simpa only [finiteCoefficientMoment, ← Fin.sum_univ_eq_sum_range] using
    (coefficientMoment_hasSum E dual t ht j b).tendsto_sum_nat

/-- A common entry formula for the actual original and dual terminal matrices. -/
def terminalEntry (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ)
    (B n : ℕ) {Q : ℕ} (a : Fin (B + Q)) (j : ℕ) : ℝ :=
  if j < n + 1 then
    if a.val < B then moment E dual t (X ^ j) a.val else 0
  else if a.val = B + (j - (n + 1)) then 1 else 0

theorem originalTerminal_entry (E : BoundedPaths.Environment) (t : ℝ) (B Q n : ℕ)
    (a : Fin (B + Q)) (j : Fin (2 * n + 1)) :
    originalTerminal E t B Q n a j = terminalEntry E false t B n a j.val := by
  simp [originalTerminal, castTerminal, terminal, terminalEntry, moment,
    BoundedSpectralMeasure.activeMeasure]

theorem dualTerminal_entry (E : BoundedPaths.Environment) (t : ℝ) (B Q n : ℕ)
    (a : Fin (B + Q)) (j : Fin (2 * n + 2)) :
    dualTerminal E t B Q n a j = terminalEntry E true t B n a j.val := by
  simp [dualTerminal, castTerminal, terminal, terminalEntry, moment,
    BoundedSpectralMeasure.activeMeasure]

open VirtualPolynomialBasis PropagatedPolynomialBasis

theorem realRow_dot_terminalEntry (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (B Q n c j : ℕ) :
    (∑ a : Fin (B + Q), realRow Q (coefficientRow E.rates dual B c) a *
      terminalEntry E dual t B n a j) =
      if j < n + 1 then finiteCoefficientMoment E dual t B c j else 0 := by
  rw [Fin.sum_univ_add]
  by_cases hj : j < n + 1
  · simp [terminalEntry, hj, realRow, coefficientRow, finiteCoefficientMoment, mul_comm]
  · have he (a : Fin B) : a.val ≠ B + (j - (n + 1)) := by have := a.isLt; omega
    simp [terminalEntry, hj, realRow, he]

theorem dummyRow_dot_terminalEntry (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (B Q n j : ℕ) (q : Fin Q) :
    (∑ a : Fin (B + Q), dummyRow B q a * terminalEntry E dual t B n a j) =
      if j < n + 1 then 0 else if q.val = j - (n + 1) then 1 else 0 := by
  simp only [dummyRow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  simp [terminalEntry]

/-- A finite or infinite coefficient-moment block with the permanent dummy
rows written explicitly in the actual insertion order. -/
def gramFromPairing (E : BoundedPaths.Environment) (n d : ℕ) (C : ℕ → ℕ → ℝ) :
    Matrix (Fin d) (Fin d) ℝ := fun i j =>
  if i.val % 2 = 0 then
    if j.val < n + 1 then
      ((-1 : ℝ) ^ (i.val / 2) * E.rates.birth 0 ^ (n - i.val / 2)) *
        C (n - i.val / 2) j.val
    else 0
  else if j.val < n + 1 then 0 else if i.val / 2 = j.val - (n + 1) then 1 else 0

def coefficientMomentGram (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ)
    (n d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  gramFromPairing E n d (coefficientMoment E dual t)

theorem originalGram_eq_pairing (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (B Q : ℕ) (hQ : 2 * n + 1 ≤ Q) :
    originalGram E t B Q n =
      gramFromPairing E n (2 * n + 1) (finiteCoefficientMoment E false t B) := by
  ext i j
  change (∑ a : Fin (B + Q),
    DetStructures.EynardMehta.virtualBasis (phi E.rates B Q) (injection B Q)
      (2 * n + 1) i a * originalTerminal E t B Q n a j) = _
  simp_rw [originalTerminal_entry]
  by_cases hi : i.val % 2 = 0
  · simp_rw [original_row_even E.positive E.halfLine B Q n i hi, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, realRow_dot_terminalEntry]
    by_cases hj : j.val < n + 1 <;> simp [gramFromPairing, hi, hj, mul_assoc]
  · have hi' : i.val % 2 = 1 := by omega
    rw [original_row_odd E.positive E.halfLine B Q n (by omega) i hi']
    rw [dummyRow_dot_terminalEntry]
    simp [gramFromPairing, hi]

theorem dualGram_eq_pairing (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (B Q : ℕ) (hQ : 2 * n + 2 ≤ Q) :
    dualGram E t B Q n =
      gramFromPairing E n (2 * n + 2) (finiteCoefficientMoment E true t B) := by
  ext i j
  change (∑ a : Fin (B + Q),
    DetStructures.EynardMehta.virtualBasis (phi E.rates B Q) (injection B Q)
      (2 * n + 2) i a * dualTerminal E t B Q n a j) = _
  simp_rw [dualTerminal_entry]
  by_cases hi : i.val % 2 = 0
  · simp_rw [dual_row_even E.positive E.halfLine B Q n i hi, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, realRow_dot_terminalEntry]
    by_cases hj : j.val < n + 1 <;> simp [gramFromPairing, hi, hj, mul_assoc]
  · have hi' : i.val % 2 = 1 := by omega
    rw [dual_row_odd E.positive E.halfLine B Q n (by omega) i hi']
    rw [dummyRow_dot_terminalEntry]
    simp [gramFromPairing, hi]

/-- All entries converge simultaneously to the concrete coefficient-moment
matrix. Its real block is an actually summable spectral series. -/
theorem pairingGram_tendsto (E : BoundedPaths.Environment) (dual : Bool) (n d : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun B => gramFromPairing E n d (finiteCoefficientMoment E dual t B))
      atTop (𝓝 (coefficientMomentGram E dual t n d)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases hi : i.val % 2 = 0
  · by_cases hj : j.val < n + 1
    · simpa only [gramFromPairing, coefficientMomentGram, hi, hj, ite_true] using
        (finiteCoefficientMoment_tendsto E dual t ht (n - i.val / 2) j.val).const_mul
          ((-1 : ℝ) ^ (i.val / 2) * E.rates.birth 0 ^ (n - i.val / 2))
    · simp only [gramFromPairing, coefficientMomentGram, hi, hj, ite_true, ite_false]
      exact tendsto_const_nhds
  · simp only [gramFromPairing, coefficientMomentGram, hi, ite_false]
    exact tendsto_const_nhds

theorem originalGram_tendsto (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (Q : ℕ) (hQ : 2 * n + 1 ≤ Q) :
    Tendsto (fun B => originalGram E t B Q n) atTop
      (𝓝 (coefficientMomentGram E false t n (2 * n + 1))) := by
  simp_rw [originalGram_eq_pairing E n t _ Q hQ]
  exact pairingGram_tendsto E false n (2 * n + 1) t ht

theorem dualGram_tendsto (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (Q : ℕ) (hQ : 2 * n + 2 ≤ Q) :
    Tendsto (fun B => dualGram E t B Q n) atTop
      (𝓝 (coefficientMomentGram E true t n (2 * n + 2))) := by
  simp_rw [dualGram_eq_pairing E n t _ Q hQ]
  exact pairingGram_tendsto E true n (2 * n + 2) t ht

                                                                            
theorem original_limit_det (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    (coefficientMomentGram E false t n (2 * n + 1)).det =
      PackedPolynomial.scalar E.rates (n + 1) := by
  exact tendsto_nhds_unique
    (continuous_id.matrix_det.continuousAt.tendsto.comp
      (originalGram_tendsto E n t ht (2 * n + 1) le_rfl))
    (original_det_tendsto E n t ht (2 * n + 1) le_rfl)

theorem dual_limit_det (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    (coefficientMomentGram E true t n (2 * n + 2)).det =
      PackedPolynomial.scalar E.rates (n + 1) := by
  exact tendsto_nhds_unique
    (continuous_id.matrix_det.continuousAt.tendsto.comp
      (dualGram_tendsto E n t ht (2 * n + 2) le_rfl))
    (dual_det_tendsto E n t ht (2 * n + 2) le_rfl)

theorem original_limit_det_ne_zero (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    (coefficientMomentGram E false t n (2 * n + 1)).det ≠ 0 := by
  rw [original_limit_det E n t ht]
  exact PackedSpectralLaw.scalar_ne_zero E (n + 1)

theorem dual_limit_det_ne_zero (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    (coefficientMomentGram E true t n (2 * n + 2)).det ≠ 0 := by
  rw [dual_limit_det E n t ht]
  exact PackedSpectralLaw.scalar_ne_zero E (n + 1)

/-- The inverses of the actual finite original Gram matrices converge. -/
theorem original_inverse_tendsto (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (Q : ℕ) (hQ : 2 * n + 1 ≤ Q) :
    Tendsto (fun B => (originalGram E t B Q n)⁻¹) atTop
      (𝓝 (coefficientMomentGram E false t n (2 * n + 1))⁻¹) := by
  apply (continuousAt_matrix_inv _ ?_).tendsto.comp (originalGram_tendsto E n t ht Q hQ)
  simpa only [Ring.inverse_eq_inv'] using
    continuousAt_inv₀ (original_limit_det_ne_zero E n t ht)

theorem dual_inverse_tendsto (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (Q : ℕ) (hQ : 2 * n + 2 ≤ Q) :
    Tendsto (fun B => (dualGram E t B Q n)⁻¹) atTop
      (𝓝 (coefficientMomentGram E true t n (2 * n + 2))⁻¹) := by
  apply (continuousAt_matrix_inv _ ?_).tendsto.comp (dualGram_tendsto E n t ht Q hQ)
  simpa only [Ring.inverse_eq_inv'] using
    continuousAt_inv₀ (dual_limit_det_ne_zero E n t ht)

#print axioms moment_coeff_summable
#print axioms original_det_tendsto
#print axioms dual_det_tendsto
#print axioms originalGram_tendsto
#print axioms dualGram_tendsto
#print axioms original_limit_det
#print axioms dual_limit_det
#print axioms original_inverse_tendsto
#print axioms dual_inverse_tendsto

end KM.ActualGramLimit
