module

public import KM.HarmonicPolynomialIdentification
public import KM.DoobSemigroup
public import KM.SpectralTransition

   
                                                      

                                                                          
                                                                          
                                                                          
                                                           

                                                                           
                                                                     
                                                                           
                                                                       
                                                                         
                                                       
                                                                  
                                                                      
                                                                        
                                                                         
  
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial
open scoped BigOperators ENNReal
namespace KM.PackedSpectralLaw
open BoundedPaths HalfLineChambers

/-- Packed natural row `0,...,k-1`. -/
def packedOrdered (k : ℕ) : LinkIntertwining.NatOrdered k :=
  ⟨Fin.val, fun _ _ h => h⟩

/-- The actual packed chamber in the source half-line carrier. -/
def packed (E : Environment) (k : ℕ) : Chamber E.rates.lattice k :=
  sourceOrdered E.rates E.halfLine (packedOrdered k)

@[simp] theorem packed_apply (E : Environment) (k : ℕ) (i : Fin k) :
    (packed E k).val i = liveSite E i.val := rfl

/-- The appropriate actual recursive harmonic function for a positive row length. -/
def harmonic (E : Environment) (dual : Bool) (n : ℕ) :
    Chamber E.rates.lattice (n + 1) → ℝ :=
  if dual then RecursiveHarmonic.dual E.rates E.halfLine n
  else RecursiveHarmonic.original E.rates E.halfLine n

/-- Both cases are the already constructed stochastic Doob semigroups. -/
def kernel (E : Environment) (dual : Bool) (n : ℕ) (t : ℝ) :
    Chamber E.rates.lattice (n + 1) → Chamber E.rates.lattice (n + 1) → ℝ :=
  if dual then DoobTransform.dual E.rates E.halfLine n t
  else DoobTransform.original E.rates E.halfLine n t

theorem kernel_eq_scale (E : Environment) (dual : Bool) (n : ℕ) (t : ℝ)
    (x y : Chamber E.rates.lattice (n + 1)) :
    kernel E dual n t x y = kmDet E.rates dual t x y * harmonic E dual n y /
      harmonic E dual n x := by
  cases dual <;> rfl

theorem harmonic_packed (E : Environment) (dual : Bool) (n : ℕ) :
    harmonic E dual n (packed E (n + 1)) =
      PackedPolynomial.scalar E.rates (n + 1) *
        PackedPolynomial.packedConstant E.rates dual (n + 1) := by
  have hi : harmonic E dual n (packed E (n + 1)) =
      PolynomialBranching.value E.rates dual (Fin.val : Fin (n + 1) → ℕ) := by
    cases dual
    · exact (HarmonicPolynomialIdentification.sourceOrdered_identification
        E.positive E.halfLine n).1 (packedOrdered (n + 1))
    · exact (HarmonicPolynomialIdentification.sourceOrdered_identification
        E.positive E.halfLine n).2 (packedOrdered (n + 1))
  rw [hi]
  change MvPolynomial.eval (fun _ => 0)
    (MultivariatePolynomial.normalizedQExtension E.rates dual Fin.val) = _
  rw [MultivariatePolynomial.normalizedQExtension_packed E.rates E.positive dual,
    PackedPolynomial.eval_normalizedPackedExtension]

/-- The concrete triangular change from monomials to the first `k` Q-polynomials. -/
def coefficientMatrix (R : Rates) (dual : Bool) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => (Q R dual i.val).coeff j.val

theorem coefficientMatrix_det (R : Rates) (hR : PositiveRates R) (dual : Bool) (k : ℕ) :
    (coefficientMatrix R dual k).det = PackedPolynomial.packedConstant R dual k := by
  have hd (i : Fin k) : (Q R dual i.val).natDegree = i.val :=
    natDegree_eq_of_degree_eq_some (PolynomialBasis.Q_degree R hR dual i.val)
  rw [← Matrix.det_transpose]
  change (Matrix.of fun i j : Fin k => (Q R dual j.val).coeff i.val).det = _
  rw [Matrix.det_of_isUpperTriangular
    (Matrix.matrixOfPolynomials_isUpperTriangular (fun i : Fin k => Q R dual i.val)
      (fun i => (hd i).le))]
  apply Finset.prod_congr rfl
  intro i _
  change (Q R dual i.val).coeff i.val = (Q R dual i.val).leadingCoeff
  exact (congrArg (Q R dual i.val).coeff (hd i).symm).trans coeff_natDegree

                                                                            
                                                     
theorem harmonic_eq_coefficientDet (E : Environment) (dual : Bool) (n : ℕ)
    (y : Chamber E.rates.lattice (n + 1)) :
    harmonic E dual n y = PackedPolynomial.scalar E.rates (n + 1) *
      (Matrix.of fun i j : Fin (n + 1) =>
        (Q E.rates dual ((toNatOrdered E.rates E.halfLine y).val i)).coeff j.val).det := by
  cases dual
  · rw [harmonic, ite_eq_right (by decide),
      HarmonicPolynomialIdentification.original_eq_value E.positive E.halfLine,
      PolynomialBranching.value_eq_coefficientDet]
  · rw [harmonic, ite_eq_left (by decide),
      HarmonicPolynomialIdentification.dual_eq_value E.positive E.halfLine,
      PolynomialBranching.value_eq_coefficientDet]

/-- Every monomial spectral moment is a genuine integrable real function. -/
theorem integrable_monomial_moment (E : Environment) (dual : Bool) {w : Measure ℝ}
    (hw : SpectralMeasureSpec (activeRates E.rates dual) w) (hc : IsCompact w.support)
    (t : ℝ) (i m : ℕ) :
    Integrable (fun u => Real.exp (-t * u) * u ^ i * (Q E.rates dual m).eval u) w := by
  simpa only [Q_zero, eval_one, mul_one] using
    SpectralTransition.integrable_continuous_mul E dual hw hc
      (f := fun u => Real.exp (-t * u) * u ^ i) (by fun_prop) 0 m

/-- Monomial spectral moment matrix, including the destination symmetrizing weight. -/
def momentMatrix (E : Environment) (dual : Bool) (w : Measure ℝ) (t : ℝ)
    {k : ℕ} (ν : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => weight (activeRates E.rates dual) (ν j) *
    ∫ u, Real.exp (-t * u) * u ^ i.val * (Q E.rates dual (ν j)).eval u ∂w

/-- The packed transition matrix is the coefficient matrix times the moment
matrix; the proof uses only justified finite sums inside each entry. -/
theorem packed_transition_matrix (E : Environment) (dual : Bool) {w : Measure ℝ}
    (hw : SpectralMeasureSpec (activeRates E.rates dual) w) (hc : IsCompact w.support)
    (t : ℝ) (ht : 0 ≤ t) {k : ℕ} (ν : Fin k → ℕ) :
    (Matrix.of fun i j : Fin k =>
      transition E.rates dual t (liveSite E i.val) (liveSite E (ν j))) =
        coefficientMatrix E.rates dual k * momentMatrix E dual w t ν := by
  ext i j
  rw [Matrix.of_apply, SpectralTransition.transition_eq_integral E dual hw hc t ht]
  have hd : (Q E.rates dual i.val).natDegree < k := by
    rw [natDegree_eq_of_degree_eq_some (PolynomialBasis.Q_degree E.rates E.positive dual i.val)]
    exact i.isLt
  have he (u : ℝ) : (Q E.rates dual i.val).eval u =
      ∑ l : Fin k, (Q E.rates dual i.val).coeff l.val * u ^ l.val := by
    rw [eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range]
  have hf : (fun u => Real.exp (-t * u) * (Q E.rates dual i.val).eval u *
      (Q E.rates dual (ν j)).eval u) =
        (fun u => ∑ l : Fin k, (Q E.rates dual i.val).coeff l.val *
          (Real.exp (-t * u) * u ^ l.val * (Q E.rates dual (ν j)).eval u)) := by
    funext u
    rw [he]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hf, integral_finsetSum Finset.univ (fun l _ =>
    (integrable_monomial_moment E dual hw hc t l.val (ν j)).const_mul _)]
  simp only [integral_const_mul, Matrix.mul_apply, coefficientMatrix, momentMatrix, Matrix.of_apply,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The actual packed Karlin--McGregor determinant, after a finite basis change. -/
theorem packed_kmDet (E : Environment) (dual : Bool) {w : Measure ℝ}
    (hw : SpectralMeasureSpec (activeRates E.rates dual) w) (hc : IsCompact w.support)
    (t : ℝ) (ht : 0 ≤ t) {k : ℕ} (ν : LinkIntertwining.NatOrdered k) :
    kmDet E.rates dual t (packed E k) (sourceOrdered E.rates E.halfLine ν) =
      PackedPolynomial.packedConstant E.rates dual k * (momentMatrix E dual w t ν.val).det := by
  change (Matrix.of fun i j : Fin k =>
    transition E.rates dual t (liveSite E i.val) (liveSite E (ν.val j))).det = _
  rw [packed_transition_matrix E dual hw hc t ht, Matrix.det_mul,
    coefficientMatrix_det E.rates E.positive dual k]

theorem scalar_ne_zero (E : Environment) (k : ℕ) : PackedPolynomial.scalar E.rates k ≠ 0 :=
  pow_ne_zero _ (neg_ne_zero.mpr (by simpa using (E.positive.birth_nat_pos 0).ne'))

theorem packedConstant_ne_zero (E : Environment) (dual : Bool) (k : ℕ) :
    PackedPolynomial.packedConstant E.rates dual k ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact (PolynomialBasis.leadingCoeff_isUnit E.rates E.positive dual i.val).ne_zero

/-- Actual bounded Doob transition from the packed row. Its normalization is
derived by canceling the proved packed leading-coefficient product. -/
theorem packed_kernel_spectral (E : Environment) (dual : Bool) {w : Measure ℝ}
    (hw : SpectralMeasureSpec (activeRates E.rates dual) w) (hc : IsCompact w.support)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (ν : LinkIntertwining.NatOrdered (n + 1)) :
    kernel E dual n t (packed E (n + 1)) (sourceOrdered E.rates E.halfLine ν) =
      harmonic E dual n (sourceOrdered E.rates E.halfLine ν) /
        PackedPolynomial.scalar E.rates (n + 1) * (momentMatrix E dual w t ν.val).det := by
  rw [kernel_eq_scale, packed_kmDet E dual hw hc t ht, harmonic_packed]
  field_simp [scalar_ne_zero E (n + 1), packedConstant_ne_zero E dual (n + 1)]

/-- The explicit monomial-moment row, on the actual source chamber. -/
def spectralRow (E : Environment) (dual : Bool) (w : Measure ℝ) (n : ℕ) (t : ℝ)
    (y : Chamber E.rates.lattice (n + 1)) : ℝ :=
  harmonic E dual n y / PackedPolynomial.scalar E.rates (n + 1) *
    (momentMatrix E dual w t (toNatOrdered E.rates E.halfLine y).val).det

theorem packed_kernel_eq_spectralRow (E : Environment) (dual : Bool) {w : Measure ℝ}
    (hw : SpectralMeasureSpec (activeRates E.rates dual) w) (hc : IsCompact w.support)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (y : Chamber E.rates.lattice (n + 1)) :
    kernel E dual n t (packed E (n + 1)) y = spectralRow E dual w n t y := by
  simpa only [sourceOrdered_toNatOrdered, spectralRow] using
    packed_kernel_spectral E dual hw hc n t ht (toNatOrdered E.rates E.halfLine y)

/-- An equivalent product of two actual determinants. This constant follows
from harmonic identification, without invoking a printed §8 normalization. -/
theorem spectralRow_eq_coefficientDet (E : Environment) (dual : Bool) (w : Measure ℝ)
    (n : ℕ) (t : ℝ) (y : Chamber E.rates.lattice (n + 1)) :
    spectralRow E dual w n t y =
      (Matrix.of fun i j : Fin (n + 1) =>
        (Q E.rates dual ((toNatOrdered E.rates E.halfLine y).val i)).coeff j.val).det *
      (momentMatrix E dual w t (toNatOrdered E.rates E.halfLine y).val).det := by
  rw [spectralRow, harmonic_eq_coefficientDet, mul_div_cancel_left₀]
  exact scalar_ne_zero E (n + 1)

theorem kernel_zero (E : Environment) (dual : Bool) (n : ℕ)
    (x y : Chamber E.rates.lattice (n + 1)) :
    kernel E dual n 0 x y = DetStructures.delta x y := by
  cases dual
  · exact DoobTransform.original_zero E n x y
  · exact DoobTransform.lower_zero E (n + 1) x y

/-- At time zero the spectral determinant is the actual packed point mass,
by the proved semigroup identity, rather than a formal integral convention. -/
theorem spectralRow_zero (E : Environment) (dual : Bool) {w : Measure ℝ}
    (hw : SpectralMeasureSpec (activeRates E.rates dual) w) (hc : IsCompact w.support)
    (n : ℕ) (y : Chamber E.rates.lattice (n + 1)) :
    spectralRow E dual w n 0 y = DetStructures.delta (packed E (n + 1)) y := by
  rw [← packed_kernel_eq_spectralRow E dual hw hc n 0 le_rfl, kernel_zero]

/-- The parity wrapper retains the actual semigroup structure. -/
theorem kernel_stochasticSemigroup (E : Environment) (dual : Bool) (n : ℕ) :
    DetStructures.StochasticSemigroup (kernel E dual n) := by
  cases dual
  · exact DoobTransform.original_stochasticSemigroup E n
  · exact DoobTransform.dual_stochasticSemigroup E n

/-- Nonnegativity, summability and mass one are inherited from the already
proved actual Doob semigroup, after the spectral identity is established. -/
theorem spectralRow_countingProbability (E : Environment) (dual : Bool) {w : Measure ℝ}
    (hw : SpectralMeasureSpec (activeRates E.rates dual) w) (hc : IsCompact w.support)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    DetStructures.CountingProbability (spectralRow E dual w n t) := by
  have he : spectralRow E dual w n t = kernel E dual n t (packed E (n + 1)) := by
    funext y
    exact (packed_kernel_eq_spectralRow E dual hw hc n t ht y).symm
  rw [he]
  cases dual
  · exact DoobTransform.original_countingProbability E n t ht (packed E (n + 1))
  · exact DoobTransform.lower_countingProbability E (n + 1) t ht (packed E (n + 1))

/-- An actual PMF with the proved monomial-moment density. -/
def spectralPMF (E : Environment) (dual : Bool) {w : Measure ℝ}
    (hw : SpectralMeasureSpec (activeRates E.rates dual) w) (hc : IsCompact w.support)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : PMF (Chamber E.rates.lattice (n + 1)) :=
  ⟨fun y => ENNReal.ofReal (spectralRow E dual w n t y), by
    have hp := spectralRow_countingProbability E dual hw hc n t ht
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg hp.1 hp.2.1, hp.2.2, ENNReal.ofReal_one]⟩

@[simp] theorem spectralPMF_apply (E : Environment) (dual : Bool) {w : Measure ℝ}
    (hw : SpectralMeasureSpec (activeRates E.rates dual) w) (hc : IsCompact w.support)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (y : Chamber E.rates.lattice (n + 1)) :
    spectralPMF E dual hw hc n t ht y = ENNReal.ofReal (spectralRow E dual w n t y) := rfl


end KM.PackedSpectralLaw
