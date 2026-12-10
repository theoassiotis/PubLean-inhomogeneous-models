module

public import KM.CoherentSpectralMass
public import KM.NaturalSpectralApproximationTransition
public import KM.NaturalHarmonicSemigroups
public import KM.GibbsPacked

/-! The §8 coherent masses for the heat specialization of (81) and (82).
On the entire natural half-line domain these are literal packed Doob
transition probabilities. This proves the packed assertion of Lemma 8.3
and supplies the heat case of the §8 projection identities. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial
open scoped BigOperators ENNReal
namespace KM.CoherentSpectralMass
open HalfLineChambers GibbsPacked

theorem integrable_exponential_polynomial {R : Rates} (hR : PositiveRates R)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) :
    Integrable (fun x => Real.exp (-t*x) * p.eval x) (spectralMeasure R dual w) := by
  have hOriginal (q : Polynomial ℝ) : Integrable (fun x => Real.exp (-t*x) * q.eval x) w := by
    apply (integrable_polynomial_of_spectralMeasureSpec hR hw q).mono
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul q.continuous).aestronglyMeasurable
    filter_upwards [hw.ae_nonneg] with x hx
    change ‖Real.exp (-t*x) * q.eval x‖ ≤ ‖q.eval x‖
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hx))
  cases dual
  · exact hOriginal p
  · change Integrable _ (dualSpectralMeasure R w)
    rw [integrable_dualSpectralMeasure_iff hR hw]
    apply (hOriginal (C (R.birth 0)⁻¹ * X * p)).congr
    exact Filter.Eventually.of_forall fun x => by
      simp only [eval_mul, eval_C, eval_X, div_eq_mul_inv]
      ring

theorem harmonic_eq_coefficientDet (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (n : ℕ)
    (y : Chamber R.lattice (n+1)) :
    harmonic R hL dual n y = PackedPolynomial.scalar R (n+1) *
      (Matrix.of fun i j : Fin (n+1) =>
        (Q R dual ((toNatOrdered R hL y).val i)).coeff j.val).det := by
  cases dual
  · change RecursiveHarmonic.original R hL n y = _
    rw [HarmonicPolynomialIdentification.original_eq_value hR hL,
      PolynomialBranching.value_eq_coefficientDet]
  · change RecursiveHarmonic.dual R hL n y = _
    rw [HarmonicPolynomialIdentification.dual_eq_value hR hL,
      PolynomialBranching.value_eq_coefficientDet]

theorem harmonic_packed (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (n : ℕ) :
    harmonic R hL dual n (packedRow R hL (n+1)) =
      PackedPolynomial.scalar R (n+1) * PackedPolynomial.packedConstant R dual (n+1) := by
  rw [harmonic_eq_coefficientDet R hR]
  exact congrArg (PackedPolynomial.scalar R (n+1) * ·)
    (PackedSpectralLaw.coefficientMatrix_det R hR dual (n+1))

private theorem packed_transition_matrix {R : Rates} (hA : AdmissibleRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) {k : ℕ} (ν : Fin k → ℕ) :
    (Matrix.of fun i j : Fin k => transition R dual t (natSite R hL i.val)
      (natSite R hL (ν j))) =
      PackedSpectralLaw.coefficientMatrix R dual k *
        momentMatrix R dual w (fun x => Real.exp (-t*x)) ν := by
  ext i j
  rw [Matrix.of_apply, NaturalSpectralApproximation.transition_eq_integral hL hA hw dual t ht]
  have hd : (Q R dual i.val).natDegree < k := by
    rw [natDegree_eq_of_degree_eq_some (PolynomialBasis.Q_degree R hA.1 dual i.val)]
    exact i.isLt
  have hq (x : ℝ) : (Q R dual i.val).eval x =
      ∑ l : Fin k, (Q R dual i.val).coeff l.val * x ^ l.val := by
    rw [eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range]
  have hfun (x : ℝ) : Real.exp (-t*x) * (Q R dual i.val).eval x *
      (Q R dual (ν j)).eval x =
      ∑ l : Fin k, (Q R dual i.val).coeff l.val *
        (Real.exp (-t*x) * x ^ l.val * (Q R dual (ν j)).eval x) := by
    rw [hq, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hi (l : Fin k) : Integrable (fun x => Real.exp (-t*x) * x ^ l.val *
      (Q R dual (ν j)).eval x) (spectralMeasure R dual w) := by
    apply (integrable_exponential_polynomial hA.1 hw dual t ht
      (X ^ l.val * Q R dual (ν j))).congr
    exact Filter.Eventually.of_forall fun x => by
      change Real.exp (-t*x) * (X ^ l.val * Q R dual (ν j)).eval x =
        Real.exp (-t*x) * x ^ l.val * (Q R dual (ν j)).eval x
      rw [eval_mul, eval_pow, eval_X, mul_assoc]
  simp_rw [hfun]
  rw [show (if dual then dualSpectralMeasure R w else w) = spectralMeasure R dual w from rfl,
    integral_finsetSum Finset.univ (fun l _ => (hi l).const_mul _)]
  simp only [integral_const_mul, Matrix.mul_apply, PackedSpectralLaw.coefficientMatrix,
    momentMatrix, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem packed_kmDet {R : Rates} (hA : AdmissibleRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) {k : ℕ} (y : Chamber R.lattice k) :
    kmDet R dual t (packedRow R hL k) y = PackedPolynomial.packedConstant R dual k *
      (momentMatrix R dual w (fun x => Real.exp (-t*x)) (toNatOrdered R hL y).val).det := by
  let ν := toNatOrdered R hL y
  have he (j : Fin k) : natSite R hL (ν.val j) = y.val j := by
    exact congrArg (fun z : Chamber R.lattice k => z.val j) (sourceOrdered_toNatOrdered R hL y)
  unfold kmDet
  simp only [packedRow, sourceOrdered_apply]
  simp_rw [← he]
  change (Matrix.of fun i j : Fin k => transition R dual t (natSite R hL i.val)
    (natSite R hL (ν.val j))).det = _
  rw [packed_transition_matrix hA hL hw dual t ht ν.val, Matrix.det_mul,
    PackedSpectralLaw.coefficientMatrix_det R hA.1 dual]

/-- The actual canonical Doob kernel, with the parity chosen explicitly. -/
def doobKernel (R : Rates) (hL : R.lattice = .halfLine)
    (dual : Bool) (n : ℕ) (t : ℝ) :
    Chamber R.lattice (n+1) → Chamber R.lattice (n+1) → ℝ :=
  if dual then DoobTransform.dual R hL n t else DoobTransform.original R hL n t

theorem doobKernel_apply (R : Rates) (hL : R.lattice = .halfLine)
    (dual : Bool) (n : ℕ) (t : ℝ) (x y : Chamber R.lattice (n+1)) :
    doobKernel R hL dual n t x y =
      kmDet R dual t x y * harmonic R hL dual n y / harmonic R hL dual n x := by
  cases dual <;> rfl

theorem heatMass_eq_doobKernel {R : Rates} (hA : AdmissibleRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (y : Chamber R.lattice (n+1)) :
    mass R hL dual w (fun x => Real.exp (-t*x)) n y =
      doobKernel R hL dual n t (packedRow R hL (n+1)) y := by
  have hs : PackedPolynomial.scalar R (n+1) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr (by simpa using (hA.1.birth_nat_pos 0).ne'))
  have hp : PackedPolynomial.packedConstant R dual (n+1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ =>
      (PolynomialBasis.leadingCoeff_isUnit R hA.1 dual i.val).ne_zero
  rw [mass_eq_momentMatrix, doobKernel_apply, packed_kmDet hA hL hw dual t ht,
    harmonic_packed R hA.1]
  field_simp [hs, hp]

/-- Lemma 8.3, the actual packed point mass when the test function is one. -/
theorem mass_one_eq_delta {R : Rates} (hA : AdmissibleRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (n : ℕ) (y : Chamber R.lattice (n+1)) :
    mass R hL dual w (fun _ => 1) n y = DetStructures.delta (packedRow R hL (n+1)) y := by
  have h := heatMass_eq_doobKernel hA hL hw dual n 0 le_rfl y
  simp only [neg_zero, zero_mul, Real.exp_zero] at h
  rw [h]
  cases dual
  · exact DoobTransform.natural_original_zero R hA.1 hL n _ _
  · exact DoobTransform.natural_lower_zero R hA.1 hL (n+1) _ _

/-- The explicit heat specialization is a genuine summable probability row. -/
theorem heatMass_countingProbability {R : Rates} (hA : AdmissibleRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    DetStructures.CountingProbability (mass R hL dual w (fun x => Real.exp (-t*x)) n) := by
  have hN : NaturalHalfLine R := by simpa only [hL] using hA.2
  rw [funext (heatMass_eq_doobKernel hA hL hw dual n t ht)]
  cases dual
  · exact DoobTransform.natural_original_countingProbability R hA.1 hL hN n t ht _
  · exact DoobTransform.natural_lower_countingProbability R hA.1 hL hN (n+1) t ht _

#print axioms heatMass_eq_doobKernel
#print axioms mass_one_eq_delta
#print axioms heatMass_countingProbability
end KM.CoherentSpectralMass
