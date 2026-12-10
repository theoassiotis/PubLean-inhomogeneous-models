module

public import KM.PolynomialMultiplierPrefix
public import KM.CoherentFactorLaw

/-! Literal augmented terminal minors for a polynomial times heat and
their correspondence with the actual source Gibbs square laws. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Polynomial Filter
open scoped BigOperators Matrix ENNReal Topology
namespace KM.PolynomialMultiplierTransfers
open SpectralCoefficients FiniteAlternatingEnsemble FiniteGibbsCorrelations
open DetStructures.EynardMehta

private theorem activeMeasure_eq (E : BoundedPaths.Environment) (dual : Bool) :
    BoundedSpectralMeasure.activeMeasure E dual =
      CoherentSpectralMass.spectralMeasure E.rates dual (BoundedSpectralMeasure.measure E) := by
  cases dual <;> rfl

private theorem terminalMoment_eq_momentMatrix (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (p : Polynomial ℝ) {m : ℕ} (x : Fin m → ℕ) (i j : Fin m) :
    terminalMoment E dual t p j.val (x i) =
      CoherentSpectralMass.momentMatrix E.rates dual (BoundedSpectralMeasure.measure E)
        (ConcreteSpectralTails.testFunction t p) x j i := by
  rw [terminalMoment_eq_integral, activeMeasure_eq]
  unfold CoherentSpectralMass.momentMatrix ConcreteSpectralTails.testFunction
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => by ring

/-- The actual padded top minor equals the physical monomial determinant.
The permanent dummy identity contributes no scale or sign. -/
theorem terminal_padded_det (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (p : Polynomial ℝ) {B Q m q : ℕ} (hq : q ≤ Q) (x : FiniteRow m B) :
    (Matrix.submatrix (m := Fin (B+Q)) (n := Fin (m+q))
      (fun a j => terminalEntry E dual t p B m a j.val) (padRow q hq x).val id).det =
      (CoherentSpectralMass.momentMatrix E.rates dual (BoundedSpectralMeasure.measure E)
        (ConcreteSpectralTails.testFunction t p) (fun i => (x.val i).val)).det := by
  let Ψ : Matrix (Fin (B+Q)) (Fin (m+q)) ℝ :=
    fun a j => terminalEntry E dual t p B m a j.val
  let M : Matrix (Fin (m+q)) (Fin (m+q)) ℝ := Ψ.submatrix (padRow q hq x).val id
  let A : Matrix (Fin m) (Fin m) ℝ :=
    (CoherentSpectralMass.momentMatrix E.rates dual (BoundedSpectralMeasure.measure E)
        (ConcreteSpectralTails.testFunction t p) (fun i => (x.val i).val)).transpose
  have he : M.submatrix (finSumFinEquiv : Fin m ⊕ Fin q ≃ Fin (m+q)) finSumFinEquiv =
      Matrix.fromBlocks A 0 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [M, Ψ, A, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.transpose_apply,
        id_eq, finSumFinEquiv_apply_left, padRow_left, Fin.val_castAdd, terminalEntry,
        j.isLt, (x.val i).isLt, ite_true]
      exact terminalMoment_eq_momentMatrix E dual t p (fun k => (x.val k).val) i j
    · have hj : ¬ m+j.val < m := by omega
      have hi : (x.val i).val ≠ B+j.val := by have := (x.val i).isLt; omega
      simp [M, Ψ, terminalEntry, hj, hi]
    · have hi : ¬ B+i.val < B := by omega
      simp [M, Ψ, terminalEntry, j.isLt, hi]
    · have hj : ¬ m+j.val < m := by omega
      simp [M, Ψ, terminalEntry, hj, Matrix.one_apply, Fin.ext_iff]
  change M.det = _
  rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv : Fin m ⊕ Fin q ≃ Fin (m+q)),
    he, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  exact Matrix.det_transpose _

theorem encodeOriginal_terminal (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ)
    (B Q n : ℕ) (hQ : 2*n+1 ≤ Q) (x : FiniteOriginalTower B n) :
    ((finiteTerminal E t p n (2*n+1) B Q).submatrix
      (chainTop (B+Q) (2*n+1) (encodeOriginal B Q n hQ x)).val id).det =
      (CoherentSpectralMass.momentMatrix E.rates false (BoundedSpectralMeasure.measure E)
        (ConcreteSpectralTails.testFunction t p) (fun i => ((finiteOriginalTop B n x).val i).val)).det := by
  rw [encodeOriginal_top]
  have hrow : pad (Q := Q) (m := n+1) (r := 2*n+1) (by omega) (by omega)
      (finiteOriginalTop B n x) = castFiniteRow (by omega : (n+1)+n = 2*n+1)
        (padRow n (by omega) (finiteOriginalTop B n x)) := by
    symm
    exact castFiniteRow_pad_total _ _ _ _ _ _
  rw [hrow]
  have hT : finiteTerminal E t p n (2*n+1) B Q =
      castTerminal (by omega : (n+1)+n = 2*n+1)
        (fun (a : Fin (B+Q)) (j : Fin ((n+1)+n)) =>
          terminalEntry E false t p B (n+1) a j.val) := by
    ext a j
    simp [finiteTerminal, castTerminal, WeightedTransferBounds.parity]
  rw [hT, castTerminal_minor]
  exact terminal_padded_det E false t p (by omega) _

theorem encodeDual_terminal (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ)
    (B Q n : ℕ) (hQ : 2*n+2 ≤ Q) (x : FiniteDualTower B n) :
    ((finiteTerminal E t p n (2*n+2) B Q).submatrix
      (chainTop (B+Q) (2*n+2) (encodeDual B Q n hQ x)).val id).det =
      (CoherentSpectralMass.momentMatrix E.rates true (BoundedSpectralMeasure.measure E)
        (ConcreteSpectralTails.testFunction t p) (fun i => (x.2.val i).val)).det := by
  rw [encodeDual_top]
  have hrow : pad (Q := Q) (m := n+1) (r := 2*n+2) (by omega) (by omega) x.2 =
      castFiniteRow (by omega : (n+1)+(n+1) = 2*n+2)
        (padRow (n+1) (by omega) x.2) := by
    symm
    exact castFiniteRow_pad_total _ _ _ _ _ _
  rw [hrow]
  have hT : finiteTerminal E t p n (2*n+2) B Q =
      castTerminal (by omega : (n+1)+(n+1) = 2*n+2)
        (fun (a : Fin (B+Q)) (j : Fin ((n+1)+(n+1))) =>
          terminalEntry E true t p B (n+1) a j.val) := by
    ext a j
    simp [finiteTerminal, castTerminal, WeightedTransferBounds.parity]
  rw [hT, castTerminal_minor]
  exact terminal_padded_det E true t p (by omega) _

variable (E : BoundedPaths.Environment) (hA : AdmissibleRates E.rates)
  (P : CoherentFactorLaw.Parameters E.rates)

private theorem original_atom_real (n : ℕ) (x : GibbsTower.OriginalTower E.rates n) :
    (CoherentFactorLaw.original E.halfLine hA (BoundedSpectralMeasure.specification E) P n
      (GibbsState.originalState E.rates E.halfLine n x)).toReal =
      GibbsDeterminantalDensity.originalRawWeight E.rates n x *
        (CoherentSpectralMass.momentMatrix E.rates false (BoundedSpectralMeasure.measure E)
          (CoherentFactorLaw.multiplier P)
          (HalfLineChambers.toNatOrdered E.rates E.halfLine (GibbsTower.originalTop E.rates n x)).val).det /
          PackedPolynomial.scalar E.rates (n+1) := by
  rw [CoherentFactorLaw.original_apply, GibbsDeterminantalDensity.originalWeight_eq E.positive E.halfLine,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ((CoherentFactorLaw.mass_countingProbability E.halfLine hA
      (BoundedSpectralMeasure.specification E) P false n).1 _),
    ENNReal.toReal_ofReal (div_nonneg (GibbsDeterminantalDensity.originalRawWeight_nonneg E.positive n x)
      ((RecursiveHarmonic.positive E.positive E.halfLine n).1 _).le),
    CoherentSpectralMass.mass_eq_momentMatrix]
  simp only [CoherentSpectralMass.harmonic, Bool.false_eq_true, ite_false]
  field_simp [((RecursiveHarmonic.positive E.positive E.halfLine n).1 _).ne',
    PackedSpectralLaw.scalar_ne_zero E (n+1)]

private theorem dual_atom_real (n : ℕ) (x : GibbsTower.DualTower E.rates n) :
    (CoherentFactorLaw.dual E.halfLine hA (BoundedSpectralMeasure.specification E) P n
      (GibbsState.dualState E.rates E.halfLine n x)).toReal =
      GibbsDeterminantalDensity.dualRawWeight E.rates n x *
        (CoherentSpectralMass.momentMatrix E.rates true (BoundedSpectralMeasure.measure E)
          (CoherentFactorLaw.multiplier P)
          (HalfLineChambers.toNatOrdered E.rates E.halfLine (GibbsTower.dualTop E.rates n x)).val).det /
          PackedPolynomial.scalar E.rates (n+1) := by
  rw [CoherentFactorLaw.dual_apply, GibbsDeterminantalDensity.dualWeight_eq E.positive E.halfLine,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ((CoherentFactorLaw.mass_countingProbability E.halfLine hA
      (BoundedSpectralMeasure.specification E) P true n).1 _),
    ENNReal.toReal_ofReal (div_nonneg (GibbsDeterminantalDensity.dualRawWeight_nonneg E.positive n x)
      ((RecursiveHarmonic.positive E.positive E.halfLine n).2 _).le),
    CoherentSpectralMass.mass_eq_momentMatrix]
  simp only [CoherentSpectralMass.harmonic, ite_true]
  field_simp [((RecursiveHarmonic.positive E.positive E.halfLine n).2 _).ne',
    PackedSpectralLaw.scalar_ne_zero E (n+1)]

/-- Actual original Gibbs atom as the augmented determinant weight with
the exact reciprocal packed normalization. -/
theorem encodedOriginal_atom_real (n B Q : ℕ) (hQ : 2*n+1 ≤ Q) (x : FiniteOriginalTower B n) :
    (CoherentFactorLaw.original E.halfLine hA (BoundedSpectralMeasure.specification E) P n
      (originalStateMap E B n x)).toReal =
      determinantWeight E.rates (finiteTerminal E P.time (CoherentFactorLaw.factorPolynomial P.factors)
        n (2*n+1) B Q) (encodeOriginal B Q n hQ x) /
          PackedPolynomial.scalar E.rates (n+1) := by
  rw [determinantWeight, encodeOriginal_weight E.rates E.halfLine, encodeOriginal_terminal, originalStateMap]
  simpa only [CoherentFactorLaw.multiplier, sourceOriginalTower_top, realChamber,
    HalfLineChambers.toNatOrdered_sourceOrdered] using
    original_atom_real E hA P n (sourceOriginalTower E.rates E.halfLine B n x)

/-- The same dictionary for a dual top with the actual killed-dual measure. -/
theorem encodedDual_atom_real (n B Q : ℕ) (hQ : 2*n+2 ≤ Q) (x : FiniteDualTower B n) :
    (CoherentFactorLaw.dual E.halfLine hA (BoundedSpectralMeasure.specification E) P n
      (dualStateMap E B n x)).toReal =
      determinantWeight E.rates (finiteTerminal E P.time (CoherentFactorLaw.factorPolynomial P.factors)
        n (2*n+2) B Q) (encodeDual B Q n hQ x) /
          PackedPolynomial.scalar E.rates (n+1) := by
  rw [determinantWeight, encodeDual_weight E.rates E.halfLine, encodeDual_terminal, dualStateMap]
  simpa only [CoherentFactorLaw.multiplier, sourceDualTower, GibbsTower.dualTop, realChamber,
    HalfLineChambers.toNatOrdered_sourceOrdered] using
    dual_atom_real E hA P n (sourceDualTower E.rates E.halfLine B n x)

end KM.PolynomialMultiplierTransfers
