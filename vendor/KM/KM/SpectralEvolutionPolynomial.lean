module

public import KM.SpectralEvolution
public import KM.SignedCountableCauchyBinet

/-! The polynomial part of scalar spectral evolution. In the actual
Karlin–McGregor basis, multiplication by p has finite-band coefficients.
The same finite expansion gives the exact coefficient pairings used by the
chamber determinant and the polynomial/heat factorization. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial
open scoped BigOperators
namespace KM.SpectralEvolution
open CoherentSpectralMass HalfLineChambers

/-- Coefficients in the genuine active recurrence basis of p times Q_i. -/
def polynomialBasisCoeff (R : Rates) (hR : PositiveRates R) (dual : Bool)
    (p : Polynomial ℝ) (i : ℕ) : ℕ →₀ ℝ :=
  (PolynomialBasis.basis R hR dual).repr (p * Q R dual i)

theorem polynomial_expand_repr (R : Rates) (hR : PositiveRates R) (dual : Bool)
    (p : Polynomial ℝ) (i : ℕ) :
    (∑ k ∈ (polynomialBasisCoeff R hR dual p i).support,
      polynomialBasisCoeff R hR dual p i k • Q R dual k) = p * Q R dual i := by
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, PolynomialBasis.basis_apply,
    polynomialBasisCoeff] using
      (PolynomialBasis.basis R hR dual).linearCombination_repr (p * Q R dual i)

private theorem repr_eq_zero_of_natDegree_lt (R : Rates) (hR : PositiveRates R) (dual : Bool)
    (p : Polynomial ℝ) (j : ℕ) (hj : p.natDegree < j) :
    (PolynomialBasis.basis R hR dual).repr p j = 0 := by
  let S := PolynomialBasis.sequence R hR dual
  have hp : p ∈ Submodule.span ℝ (S '' Set.Iio j) := by
    rw [S.span_degreeLT (fun i _ => PolynomialBasis.leadingCoeff_isUnit R hR dual i), mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hj)
  clear hj
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i,hi,rfl⟩ := hq
    have hin : i < j := hi
    change (PolynomialBasis.basis R hR dual).repr (Q R dual i) j = 0
    rw [← PolynomialBasis.basis_apply R hR dual i, Module.Basis.repr_self_apply, ite_eq_right hin.ne]
  | zero => simp
  | add p q hp hq ihp ihq => simp [map_add, Finsupp.add_apply, ihp, ihq]
  | smul a p hp ih => simp [map_smul, Finsupp.smul_apply, ih]

theorem polynomialBasisCoeff_eq_zero_of_lt (R : Rates) (hR : PositiveRates R)
    (dual : Bool) (p : Polynomial ℝ) (i j : ℕ) (hj : i+p.natDegree < j) :
    polynomialBasisCoeff R hR dual p i j = 0 := by
  apply repr_eq_zero_of_natDegree_lt
  have hd : (Q R dual i).natDegree = i :=
    natDegree_eq_of_degree_eq_some (PolynomialBasis.Q_degree R hR dual i)
  exact natDegree_mul_le.trans_lt (by rw [hd, Nat.add_comm]; exact hj)

theorem active_weight_pos (R : Rates) (hR : PositiveRates R) (dual : Bool) (i : ℕ) :
    0 < weight (activeRates R dual) i := by
  cases dual
  · exact hR.weight_nat_pos i
  · exact hR.dualWeight_nat_pos i

theorem active_spectral_spec {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (dual : Bool) :
    SpectralMeasureSpec (activeRates R dual) (spectralMeasure R dual w) := by
  cases dual
  · exact hw
  · exact spectralMeasureSpec_dualSpectralMeasure hR hL hw

theorem spectralEntry_weighted_symmetry (R : Rates) (dual : Bool) (w : Measure ℝ)
    (ψ : ℝ → ℝ) (i j : ℕ) :
    weight (activeRates R dual) i * spectralEntry R dual w ψ i j =
      weight (activeRates R dual) j * spectralEntry R dual w ψ j i := by
  have he : (∫ x, (Q R dual i).eval x * (Q R dual j).eval x * ψ x ∂spectralMeasure R dual w) =
      ∫ x, (Q R dual j).eval x * (Q R dual i).eval x * ψ x ∂spectralMeasure R dual w := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by ring
  simp only [spectralEntry,he]
  ring

/-- Multiplying the multiplier by p expands the initial recurrence
polynomial into finitely many literal spectral rows. -/
theorem spectralEntry_mul_eq_sum_repr_left {R : Rates} (hR : PositiveRates R)
    (dual : Bool) (w : Measure ℝ) (p : Polynomial ℝ) (ψ : ℝ → ℝ) (i j : ℕ)
    (hi : ∀ k ∈ (polynomialBasisCoeff R hR dual p i).support,
      Integrable (fun x => (Q R dual k).eval x * (Q R dual j).eval x * ψ x)
        (spectralMeasure R dual w)) :
    spectralEntry R dual w (fun x => p.eval x * ψ x) i j =
      ∑ k ∈ (polynomialBasisCoeff R hR dual p i).support,
        polynomialBasisCoeff R hR dual p i k * spectralEntry R dual w ψ k j := by
  let c := polynomialBasisCoeff R hR dual p i
  have hq (x : ℝ) : p.eval x * (Q R dual i).eval x =
      ∑ k ∈ c.support, c k * (Q R dual k).eval x := by
    have h := congrArg (fun q : Polynomial ℝ => q.eval x) (polynomial_expand_repr R hR dual p i)
    simpa only [c,eval_mul,eval_finsetSum,eval_smul,smul_eq_mul] using h.symm
  have hf (x : ℝ) : (Q R dual i).eval x * (Q R dual j).eval x * (p.eval x * ψ x) =
      ∑ k ∈ c.support, c k * ((Q R dual k).eval x * (Q R dual j).eval x * ψ x) := by
    rw [show (Q R dual i).eval x * (Q R dual j).eval x * (p.eval x * ψ x) =
      (p.eval x * (Q R dual i).eval x) * (Q R dual j).eval x * ψ x by ring,
      hq, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [spectralEntry]
  simp_rw [hf]
  rw [integral_finsetSum c.support (fun k hk => (hi k hk).const_mul (c k))]
  simp only [integral_const_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change _ = c k * _
  ring

theorem spectralEntry_one {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (dual : Bool) (i j : ℕ) :
    spectralEntry R dual w (fun _ => 1) i j = if j = i then 1 else 0 := by
  have hs := (active_spectral_spec hR hL hw dual).2.2 i j
  simp only [SpectralTransition.Q_active_false] at hs
  simp only [spectralEntry, mul_one, hs.2]
  by_cases hij : i = j
  · subst i
    simp [ne_of_gt (active_weight_pos R hR dual j)]
  · simp [hij, Ne.symm hij]

theorem spectralEntry_polynomial_eq_repr {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (p : Polynomial ℝ) (i j : ℕ) :
    spectralEntry R dual w (fun x => p.eval x) i j = polynomialBasisCoeff R hR dual p i j := by
  have hi (k : ℕ) : Integrable (fun x => (Q R dual k).eval x * (Q R dual j).eval x * 1)
      (spectralMeasure R dual w) := by
    simpa only [mul_one, SpectralTransition.Q_active_false] using (active_spectral_spec hR hL hw dual).2.2 k j |>.1
  have h := spectralEntry_mul_eq_sum_repr_left hR dual w p (fun _ => 1) i j (fun k _ => hi k)
  simp only [mul_one, spectralEntry_one hR hL hw dual, mul_ite, mul_zero, Finset.sum_ite_eq] at h
  rw [h]
  split_ifs with hj
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hj).symm

/-- The polynomial row vanishes to the right of its band. -/
theorem spectralEntry_polynomial_zero_of_lt {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (p : Polynomial ℝ) (i j : ℕ) (hj : i+p.natDegree < j) :
    spectralEntry R dual w (fun x => p.eval x) i j = 0 := by
  rw [spectralEntry_polynomial_eq_repr hR hL hw]
  exact polynomialBasisCoeff_eq_zero_of_lt R hR dual p i j hj

/-- The opposite side of the band follows from exact weighted symmetry. -/
theorem spectralEntry_polynomial_zero_of_gt {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (p : Polynomial ℝ) (i j : ℕ) (hi : j+p.natDegree < i) :
    spectralEntry R dual w (fun x => p.eval x) i j = 0 := by
  apply mul_left_cancel₀ (active_weight_pos R hR dual i).ne'
  rw [spectralEntry_weighted_symmetry, spectralEntry_polynomial_zero_of_lt hR hL hw dual p j i hi,
    mul_zero, mul_zero]

/-- The spectral polynomial row has exactly the corresponding jet sums,
proved on its finite basis support. -/
theorem spectralEntry_polynomial_coeff_hasSum {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (p : Polynomial ℝ) (i r : ℕ) :
    HasSum (fun j => spectralEntry R dual w (fun x => p.eval x) i j * (Q R dual j).coeff r)
      ((p * Q R dual i).coeff r) := by
  simp only [spectralEntry_polynomial_eq_repr hR hL hw]
  have he := congrArg (fun q : Polynomial ℝ => q.coeff r) (polynomial_expand_repr R hR dual p i)
  simp only [finsetSum_coeff, coeff_smul, smul_eq_mul] at he
  rw [← he]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  rw [Finsupp.notMem_support_iff.mp hj, zero_mul]

#print axioms spectralEntry_polynomial_eq_repr
#print axioms spectralEntry_polynomial_coeff_hasSum
end KM.SpectralEvolution
