module

public import KM.PackedSpectralLaw
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.Interval.Finset.Fin

                                                                        
                                                                      
                                                                     
                                                                     
                                                
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial
open scoped BigOperators
namespace KM.CoherentSpectralMass
open HalfLineChambers

/-- The original measure and its literal killed-dual density. -/
def spectralMeasure (R : Rates) (dual : Bool) (w : Measure ℝ) : Measure ℝ :=
  if dual then dualSpectralMeasure R w else w

def harmonic (R : Rates) (hL : R.lattice = .halfLine) (dual : Bool) (n : ℕ) :
    Chamber R.lattice (n + 1) → ℝ :=
  if dual then RecursiveHarmonic.dual R hL n else RecursiveHarmonic.original R hL n

/-- The source determinant with particle coordinates in its rows and
descending powers of the negative spectral variable in its columns. -/
def signedMatrix (R : Rates) (dual : Bool) (w : Measure ℝ) (ψ : ℝ → ℝ)
    {k : ℕ} (ν : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => weight (activeRates R dual) (ν i) *
    ∫ x, (Q R dual (ν i)).eval x * (-x) ^ j.rev.val * ψ x
      ∂spectralMeasure R dual w

/-- The transposed ascending monomial moment matrix. -/
def momentMatrix (R : Rates) (dual : Bool) (w : Measure ℝ) (ψ : ℝ → ℝ)
    {k : ℕ} (ν : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => weight (activeRates R dual) (ν j) *
    ∫ x, ψ x * x ^ i.val * (Q R dual (ν j)).eval x ∂spectralMeasure R dual w

/-- Formula (81) for the original parity, formula (82) for the dual parity.
Both use the reciprocal §7 scalar for the actual row length. -/
def mass (R : Rates) (hL : R.lattice = .halfLine) (dual : Bool)
    (w : Measure ℝ) (ψ : ℝ → ℝ) (n : ℕ) (y : Chamber R.lattice (n+1)) : ℝ :=
  (PackedPolynomial.scalar R (n+1))⁻¹ *
    (signedMatrix R dual w ψ (toNatOrdered R hL y).val).det * harmonic R hL dual n y

private theorem sum_val (k : ℕ) : (∑ i : Fin k, i.val) = k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.choose_succ_succ,
      Nat.choose_one_right, add_comm]

private theorem sum_rev_val (k : ℕ) : (∑ i : Fin k, i.rev.val) = k.choose 2 := by
  exact (Equiv.sum_comp Fin.revPerm Fin.val).trans (sum_val k)

private theorem reversal_sign (k : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ) : ℝ) = (-1) ^ k.choose 2 := by
  let v : Fin k → ℝ := fun i => i.val
  let V := Matrix.vandermonde v
  have hv : Function.Injective v := fun i j h => Fin.ext (by
    change (i.val : ℝ) = j.val at h
    exact_mod_cast h)
  have hV : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hv
  apply mul_right_cancel₀ hV
  rw [← Matrix.det_permute]
  change (Matrix.vandermonde (v ∘ Fin.revPerm)).det = _ * V.det
  have hsum (i : Fin k) : v i.rev + v i = (k-1 : ℕ) := by
    change ((i.rev.val : ℕ) : ℝ) + i.val = ((k-1 : ℕ) : ℝ)
    exact_mod_cast (show i.rev.val + i.val = k-1 by simp only [Fin.val_rev]; omega)
  have hdiff (i j : Fin k) :
      v (Fin.revPerm j) - v (Fin.revPerm i) = -(v j - v i) := by
    simp only [Fin.revPerm_apply]
    linarith [hsum i, hsum j]
  rw [show V.det = (Matrix.vandermonde v).det from rfl]
  simp_rw [Matrix.det_vandermonde, Function.comp_apply, hdiff, Finset.prod_neg, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, show (∑ i : Fin k, (Finset.Ioi i).card) = k.choose 2 by
    simpa only [Fin.card_Ioi, Fin.val_rev, Nat.sub_sub, add_comm] using sum_rev_val k]

/-- The source positive-power matrix also orders the degrees from largest
to smallest, with the particle coordinate as row index. -/
def positiveMatrix (R : Rates) (dual : Bool) (w : Measure ℝ) (ψ : ℝ → ℝ)
    {k : ℕ} (ν : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  (momentMatrix R dual w ψ ν).transpose.submatrix id Fin.revPerm

theorem positiveMatrix_apply (R : Rates) (dual : Bool) (w : Measure ℝ) (ψ : ℝ → ℝ)
    {k : ℕ} (ν : Fin k → ℕ) (i j : Fin k) :
    positiveMatrix R dual w ψ ν i j =
      weight (activeRates R dual) (ν i) *
        ∫ x, ψ x * x ^ j.rev.val * (Q R dual (ν i)).eval x ∂spectralMeasure R dual w := rfl

theorem positiveMatrix_det (R : Rates) (dual : Bool) (w : Measure ℝ) (ψ : ℝ → ℝ)
    {k : ℕ} (ν : Fin k → ℕ) :
    (positiveMatrix R dual w ψ ν).det =
      (-1) ^ k.choose 2 * (momentMatrix R dual w ψ ν).det := by
  rw [positiveMatrix, Matrix.det_permute', Matrix.det_transpose, reversal_sign]

/-- The sign from reversal cancels that from the negative monomials. -/
theorem signedMatrix_det (R : Rates) (dual : Bool) (w : Measure ℝ) (ψ : ℝ → ℝ)
    {k : ℕ} (ν : Fin k → ℕ) :
    (signedMatrix R dual w ψ ν).det = (momentMatrix R dual w ψ ν).det := by
  let A := (momentMatrix R dual w ψ ν).transpose
  let d : Fin k → ℝ := fun j => (-1) ^ j.rev.val
  have hM : signedMatrix R dual w ψ ν = A.submatrix id Fin.revPerm * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    change weight (activeRates R dual) (ν i) *
      (∫ x, (Q R dual (ν i)).eval x * (-x) ^ j.rev.val * ψ x ∂spectralMeasure R dual w)
      = (weight (activeRates R dual) (ν i) *
        ∫ x, ψ x * x ^ j.rev.val * (Q R dual (ν i)).eval x ∂spectralMeasure R dual w) *
          (-1) ^ j.rev.val
    have h (x : ℝ) : (Q R dual (ν i)).eval x * (-x) ^ j.rev.val * ψ x =
        (-1) ^ j.rev.val * (ψ x * x ^ j.rev.val * (Q R dual (ν i)).eval x) := by
      rw [show (-x) ^ j.rev.val = (-1 : ℝ) ^ j.rev.val * x ^ j.rev.val by
        rw [← mul_pow, neg_one_mul]]
      ring
    simp_rw [h, integral_const_mul]
    ring
  rw [hM, Matrix.det_mul, Matrix.det_permute', Matrix.det_diagonal, reversal_sign]
  dsimp only [d]
  rw [Finset.prod_pow_eq_pow_sum, sum_rev_val]
  rw [show A.det = (momentMatrix R dual w ψ ν).det by simp [A]]
  rw [mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

                                                                         
                                                          
theorem mass_eq_momentMatrix (R : Rates) (hL : R.lattice = .halfLine) (dual : Bool)
    (w : Measure ℝ) (ψ : ℝ → ℝ) (n : ℕ) (y : Chamber R.lattice (n+1)) :
    mass R hL dual w ψ n y =
      harmonic R hL dual n y / PackedPolynomial.scalar R (n+1) *
        (momentMatrix R dual w ψ (toNatOrdered R hL y).val).det := by
  rw [mass, signedMatrix_det, div_eq_mul_inv]
  ring

/-- The literal positive-power rewrites of (81) and (82). -/
theorem mass_eq_positiveMatrix (R : Rates) (hL : R.lattice = .halfLine) (dual : Bool)
    (w : Measure ℝ) (ψ : ℝ → ℝ) (n : ℕ) (y : Chamber R.lattice (n+1)) :
    mass R hL dual w ψ n y =
      (R.birth 0 ^ (n+1).choose 2)⁻¹ *
        (positiveMatrix R dual w ψ (toNatOrdered R hL y).val).det *
        harmonic R hL dual n y := by
  rw [mass, signedMatrix_det, positiveMatrix_det, PackedPolynomial.scalar,
    show -R.birth 0 = (-1 : ℝ) * R.birth 0 by ring,
    mul_pow, mul_inv_rev]
  simp only [← inv_pow, inv_neg, inv_one]
  ring

#print axioms signedMatrix_det
#print axioms mass_eq_momentMatrix
#print axioms mass_eq_positiveMatrix
end KM.CoherentSpectralMass
