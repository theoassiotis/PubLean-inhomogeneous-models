module

public import KM.NaturalCoherentHeatMass
public import KM.SignedCountableCauchyBinet

                                                                 
                                                                     
                                                                        
                                                                         
                                                                             
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial Filter
open scoped BigOperators Topology
namespace KM.CoherentSpectralMass
open HalfLineChambers
open DetStructures.KM.CountableCauchyBinet (Ordered box)

/-- The one-variable coefficients of the ascending monomial multiples of
the multiplier. The weight belongs to the polynomial site. -/
def generatingCoefficient (R : Rates) (dual : Bool) (w : Measure ℝ)
    (ψ : ℝ → ℝ) (k : ℕ) : Matrix (Fin k) ℕ ℝ :=
  Matrix.of fun i u => weight (activeRates R dual) u *
    ∫ x, ψ x * x ^ i.val * (Q R dual u).eval x ∂spectralMeasure R dual w

/-- The paper's normalized multivariate polynomial evaluation, including
its confluent value when spectral points repeat. -/
def generatingWeight (R : Rates) (hL : R.lattice = .halfLine) (dual : Bool)
    (n : ℕ) (ν : Ordered (n+1)) (x : Fin (n+1) → ℝ) : ℝ :=
  MvPolynomial.eval x (MultivariatePolynomial.normalizedQExtension R dual ν.val) /
    harmonic R hL dual n (sourceOrdered R hL ν)

private theorem rateScalar_ne_zero (R : Rates) (hR : PositiveRates R) (k : ℕ) :
    PackedPolynomial.scalar R k ≠ 0 :=
  pow_ne_zero _ (neg_ne_zero.mpr (hR.birth_nat_pos 0).ne')

private theorem harmonic_ne_zero (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (n : ℕ)
    (y : Chamber R.lattice (n+1)) : harmonic R hL dual n y ≠ 0 := by
  cases dual
  · exact ((RecursiveHarmonic.positive hR hL n).1 y).ne'
  · exact ((RecursiveHarmonic.positive hR hL n).2 y).ne'

                                                                          
                                                                  
theorem mass_mul_generatingWeight (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (w : Measure ℝ)
    (ψ : ℝ → ℝ) (n : ℕ) (ν : Ordered (n+1)) (x : Fin (n+1) → ℝ)
    (hx : Function.Injective x) :
    mass R hL dual w ψ n (sourceOrdered R hL ν) * generatingWeight R hL dual n ν x =
      SignedCountableCauchyBinet.minorProduct (generatingCoefficient R dual w ψ (n+1))
        (Matrix.of fun u j => (Q R dual u).eval (x j)) ν / PackedPolynomial.vandermonde x := by
  rw [mass_eq_momentMatrix, toNatOrdered_sourceOrdered, generatingWeight,
    MultivariatePolynomial.eval_normalizedQExtension_agrees R dual ν.val x hx]
  change _ = (momentMatrix R dual w ψ ν.val).det *
    (PackedPolynomial.evaluationMatrix R dual ν.val x).det / PackedPolynomial.vandermonde x
  rw [PackedPolynomial.quotient]
  field_simp [rateScalar_ne_zero R hR (n+1), harmonic_ne_zero R hR hL dual n _]

private theorem generatingMatrix_det {k : ℕ} (ψ : ℝ → ℝ) (x : Fin k → ℝ) :
    (Matrix.of fun i j : Fin k => (x j) ^ i.val * ψ (x j)).det =
      PackedPolynomial.vandermonde x * ∏ j, ψ (x j) := by
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun j => ψ (x j))
  have hM : (Matrix.of fun i j : Fin k => (x j) ^ i.val * ψ (x j)) =
      (Matrix.vandermonde x).transpose * D := by
    ext i j
    simp [D, Matrix.mul_diagonal, Matrix.vandermonde]
  rw [hM, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  rfl

/-- Corrected (83) under the paper's ordered one-variable convergence
hypothesis, over chambers whose every site is less than the cutoff. -/
theorem lemma83_ordered (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (w : Measure ℝ)
    (ψ : ℝ → ℝ) (n : ℕ) (x : Fin (n+1) → ℝ) (hx : Function.Injective x)
    (hentry : ∀ i j, Tendsto (fun b : ℕ => ∑ u ∈ Finset.range b,
      generatingCoefficient R dual w ψ (n+1) i u * (Q R dual u).eval (x j))
      atTop (𝓝 ((x j) ^ i.val * ψ (x j)))) :
    Tendsto (fun b : ℕ => ∑ ν ∈ box (n+1) b,
      mass R hL dual w ψ n (sourceOrdered R hL ν) * generatingWeight R hL dual n ν x)
      atTop (𝓝 (∏ j, ψ (x j))) := by
  have hV : PackedPolynomial.vandermonde x ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have h := (SignedCountableCauchyBinet.tendsto_box_minorProduct
    (generatingCoefficient R dual w ψ (n+1))
    (Matrix.of fun u j => (Q R dual u).eval (x j))
    (Matrix.of fun i j => (x j)^i.val * ψ (x j)) hentry).div_const
      (PackedPolynomial.vandermonde x)
  rw [generatingMatrix_det, mul_div_cancel_left₀ _ hV] at h
  refine h.congr fun b => ?_
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ν _
  exact (mass_mul_generatingWeight R hR hL dual w ψ n ν x hx).symm

/-- The unordered form of (83) requires genuine entrywise sums and gives
an absolutely summable real chamber series. -/
theorem lemma83_unordered (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (w : Measure ℝ)
    (ψ : ℝ → ℝ) (n : ℕ) (x : Fin (n+1) → ℝ) (hx : Function.Injective x)
    (hentry : ∀ i j, HasSum (fun u =>
      generatingCoefficient R dual w ψ (n+1) i u * (Q R dual u).eval (x j))
      ((x j) ^ i.val * ψ (x j))) :
    HasSum (fun ν : Ordered (n+1) =>
      mass R hL dual w ψ n (sourceOrdered R hL ν) * generatingWeight R hL dual n ν x)
      (∏ j, ψ (x j)) := by
  have hV : PackedPolynomial.vandermonde x ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have h := (SignedCountableCauchyBinet.determinant_comp
    (generatingCoefficient R dual w ψ (n+1))
    (Matrix.of fun u j => (Q R dual u).eval (x j))
    (Matrix.of fun i j => (x j)^i.val * ψ (x j)) hentry).div_const
      (PackedPolynomial.vandermonde x)
  rw [generatingMatrix_det, mul_div_cancel_left₀ _ hV] at h
  exact h.congr_fun fun ν => mass_mul_generatingWeight R hR hL dual w ψ n ν x hx

/-- Multiplication by the Taylor coefficients of a scalar multiplier, on
truncated coefficient rows in their ascending order. -/
def jetMultiplier (k : ℕ) (a : ℕ → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => if i ≤ j then a (j.val-i.val) else 0

theorem jetMultiplier_det (k : ℕ) (a : ℕ → ℝ) :
    (jetMultiplier k a).det = (a 0)^k := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [jetMultiplier]
  · intro i j hij
    exact ite_eq_right (not_le_of_gt hij)

/-- Corrected total-mass claim in Lemma 8.3. Each entry gives the true
unordered pairing with the requested coefficient of a Karlin–McGregor
polynomial. The jet of the multiplier, up to the required order, has
constant coefficient equal to its value at zero. -/
theorem lemma83_mass (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (w : Measure ℝ)
    (ψ : ℝ → ℝ) (n : ℕ) (a : ℕ → ℝ) (ha : a 0 = ψ 0)
    (hentry : ∀ i j, HasSum (fun u =>
      generatingCoefficient R dual w ψ (n+1) i u * (Q R dual u).coeff j.val)
      (jetMultiplier (n+1) a i j)) :
    HasSum (mass R hL dual w ψ n) ((ψ 0)^(n+1)) := by
  have h := SignedCountableCauchyBinet.determinant_comp
    (generatingCoefficient R dual w ψ (n+1))
    (Matrix.of fun u j => (Q R dual u).coeff j.val) (jetMultiplier (n+1) a) hentry
  rw [jetMultiplier_det, ha] at h
  apply (sourceOrderedEquiv R hL (n+1)).hasSum_iff.mp
  apply h.congr_fun
  intro ν
  change mass R hL dual w ψ n (sourceOrdered R hL ν) =
    (momentMatrix R dual w ψ ν.val).det *
      (Matrix.of fun i j : Fin (n+1) => (Q R dual (ν.val i)).coeff j.val).det
  rw [mass_eq_momentMatrix, harmonic_eq_coefficientDet R hR,
    toNatOrdered_sourceOrdered, mul_div_cancel_left₀ _ (rateScalar_ne_zero R hR _), mul_comm]

#print axioms lemma83_ordered
#print axioms lemma83_unordered
#print axioms lemma83_mass
end KM.CoherentSpectralMass
