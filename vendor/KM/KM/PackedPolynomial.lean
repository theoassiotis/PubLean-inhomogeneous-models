module

public import KM.PolynomialBasis
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The packed row in §7

The matrix in (67),(68) has polynomial indices as rows and spectral variables
as columns. It is the transpose of Mathlib's evaluation matrix. For the packed
row `0,...,k-1`, its determinant is a Vandermonde times a constant. Thus that
constant, as an actual multivariate polynomial, extends the quotient across
coincident spectral variables. No totalized quotient at a zero denominator is
identified with that extension.

The proof uses
`Mathlib.LinearAlgebra.Vandermonde`, evaluation matrix factorization and
`det_vandermonde_ne_zero_iff`; triangular coefficient determinant from
`Mathlib.LinearAlgebra.Matrix.Block`. All degree hypotheses are discharged by
`KM.PolynomialBasis.Q_degree`.
-/
@[expose] public section
noncomputable section
open scoped BigOperators
open Polynomial
namespace KM.PackedPolynomial

/-- The nonmonic version of the polynomial evaluation determinant. The
polynomial index is the row, hence the explicit transpose in the proof. -/
theorem det_eval_eq_vandermonde_mul_leadingCoeff
    {A : Type*} [CommRing A] {k : ℕ} (p : Fin k → Polynomial A)
    (hp : ∀ i, (p i).natDegree = i.val) (x : Fin k → A) :
    (Matrix.of fun i j => (p i).eval (x j)).det =
      (Matrix.vandermonde x).det * ∏ i, (p i).leadingCoeff := by
  have hc : (Matrix.of fun i j : Fin k => (p j).coeff i.val).det =
      ∏ i, (p i).leadingCoeff := by
    rw [Matrix.det_of_isUpperTriangular
      (Matrix.matrixOfPolynomials_isUpperTriangular p (fun i => (hp i).le))]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Matrix.of_apply, ← hp i, coeff_natDegree]
  calc
    _ = (Matrix.of fun i j => (p j).eval (x i)).det := by
      rw [← Matrix.det_transpose]
      rfl
    _ = _ := by
      rw [Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials
        x p (fun i => (hp i).le), Matrix.det_mul, hc]

/-- Source orientation: the site/polynomial index is the row and the spectral
variable is the column, as in §7 (67),(68). -/
def evaluationMatrix (R : Rates) (dual : Bool) {k : ℕ}
    (ν : Fin k → ℕ) (x : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => (Q R dual (ν i)).eval (x j)

/-- The denominator in §7 (67),(68), with factors `x j - x i` for `i < j`. -/
def vandermonde {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  (Matrix.vandermonde x).det

theorem vandermonde_eq_product {k : ℕ} (x : Fin k → ℝ) :
    vandermonde x = ∏ i, ∏ j ∈ Finset.Ioi i, (x j - x i) :=
  Matrix.det_vandermonde x

/-- The literal determinant quotient in (67),(68). Its interpretation as a
polynomial is asserted below only for the packed row and only after proving
agreement where the denominator is nonzero. -/
def quotient (R : Rates) (dual : Bool) {k : ℕ}
    (ν : Fin k → ℕ) (x : Fin k → ℝ) : ℝ :=
  (evaluationMatrix R dual ν x).det / vandermonde x

/-- The packed-row quotient's constant polynomial value. -/
def packedConstant (R : Rates) (dual : Bool) (k : ℕ) : ℝ :=
  ∏ i : Fin k, (Q R dual i.val).leadingCoeff

/-- A genuine multivariate polynomial extension at the packed row. -/
def packedExtension (R : Rates) (dual : Bool) (k : ℕ) : MvPolynomial (Fin k) ℝ :=
  MvPolynomial.C (packedConstant R dual k)

theorem packed_determinant (R : Rates) (hR : PositiveRates R) (dual : Bool)
    {k : ℕ} (x : Fin k → ℝ) :
    (evaluationMatrix R dual Fin.val x).det =
      vandermonde x * packedConstant R dual k :=
  det_eval_eq_vandermonde_mul_leadingCoeff (fun i => Q R dual i.val)
    (fun i => natDegree_eq_of_degree_eq_some (PolynomialBasis.Q_degree R hR dual i.val)) x

theorem packed_quotient (R : Rates) (hR : PositiveRates R) (dual : Bool)
    {k : ℕ} (x : Fin k → ℝ) (hx : Function.Injective x) :
    quotient R dual Fin.val x = packedConstant R dual k := by
  unfold quotient
  rw [packed_determinant R hR dual, mul_div_cancel_left₀]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hx

@[simp] theorem eval_packedExtension (R : Rates) (dual : Bool) {k : ℕ}
    (x : Fin k → ℝ) :
    MvPolynomial.eval x (packedExtension R dual k) = packedConstant R dual k := by
  simp [packedExtension]

theorem packedExtension_agrees (R : Rates) (hR : PositiveRates R) (dual : Bool)
    {k : ℕ} (x : Fin k → ℝ) (hx : Function.Injective x) :
    MvPolynomial.eval x (packedExtension R dual k) = quotient R dual Fin.val x := by
  rw [eval_packedExtension, packed_quotient R hR dual x hx]

/-- Explicit off-diagonal formula in the determinant orientation of (67),(68).
Injectivity is needed exactly to divide by the Vandermonde. -/
theorem packed_quotient_eq_determinant_product (R : Rates) (hR : PositiveRates R)
    (dual : Bool) {k : ℕ} (x : Fin k → ℝ) (hx : Function.Injective x) :
    (Matrix.of fun i j : Fin k => (Q R dual i.val).eval (x j)).det /
      (∏ i, ∏ j ∈ Finset.Ioi i, (x j - x i)) =
        ∏ i : Fin k, (Q R dual i.val).leadingCoeff := by
  simpa only [quotient, evaluationMatrix, vandermonde, Matrix.det_vandermonde,
    packedConstant] using packed_quotient R hR dual x hx

/-- The same identity inside the polynomial ring itself, before any spectral
variables are substituted. This is a polynomial divisibility statement, not
a choice of a value for `0 / 0`. -/
theorem packed_polynomial_determinant (R : Rates) (hR : PositiveRates R)
    (dual : Bool) (k : ℕ) :
    (Matrix.of fun i j : Fin k =>
      (Q R dual i.val).eval₂ MvPolynomial.C (MvPolynomial.X j)).det =
      (Matrix.vandermonde (MvPolynomial.X : Fin k → MvPolynomial (Fin k) ℝ)).det *
        packedExtension R dual k := by
  have h := det_eval_eq_vandermonde_mul_leadingCoeff
    (fun i : Fin k => (Q R dual i.val).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin k) ℝ))
    (fun i => (natDegree_map_eq_of_injective (MvPolynomial.C_injective _ _) _).trans
      (natDegree_eq_of_degree_eq_some (PolynomialBasis.Q_degree R hR dual i.val)))
    (MvPolynomial.X : Fin k → MvPolynomial (Fin k) ℝ)
  simpa only [Polynomial.eval_map, leadingCoeff_map_of_injective (MvPolynomial.C_injective _ _),
    ← map_prod, packedExtension, packedConstant] using h

@[simp] theorem packedConstant_zero (R : Rates) (dual : Bool) :
    packedConstant R dual 0 = 1 := by simp [packedConstant]

@[simp] theorem packedConstant_one (R : Rates) (dual : Bool) :
    packedConstant R dual 1 = 1 := by simp [packedConstant]

theorem packedConstant_succ (R : Rates) (dual : Bool) (k : ℕ) :
    packedConstant R dual (k + 1) =
      packedConstant R dual k * (Q R dual k).leadingCoeff := by
  simp only [packedConstant, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]

/-- The leading term of the first recurrence polynomial, with its sign made
explicit. This calculation does not require endpoint reflection. -/
theorem leadingCoeff_C_sub_X (a : ℝ) :
    (C a - (X : Polynomial ℝ)).leadingCoeff = -1 := by
  rw [show C a - (X : Polynomial ℝ) = -(X - C a) by ring,
    leadingCoeff_neg, leadingCoeff_X_sub_C]

/-- Leading coefficient recurrence of the concrete three-term sequence. The
lower-degree death term cannot affect the leading coefficient. -/
theorem polynomials_leadingCoeff_succ (b d : ℕ → ℝ)
    (hb : ∀ n, b n ≠ 0) (n : ℕ) :
    (polynomials b d (n + 1)).leadingCoeff =
      -(b n)⁻¹ * (polynomials b d n).leadingCoeff := by
  cases n with
  | zero =>
    rw [polynomials_one, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C_sub_X]
    simp
  | succ n =>
    have hA : ((C (b (n + 1) + d (n + 1)) - X) *
        polynomials b d (n + 1)).degree = ((n + 2 : ℕ) : WithBot ℕ) := by
      rw [degree_mul, PolynomialBasis.degree_C_sub_X,
        PolynomialBasis.degree_polynomials b d hb]
      norm_cast
      omega
    have hB : (C (d (n + 1)) * polynomials b d n).degree ≤ (n : ℕ) := by
      calc
        _ ≤ (C (d (n + 1))).degree + (polynomials b d n).degree := degree_mul_le _ _
        _ ≤ 0 + (n : ℕ) := add_le_add degree_C_le
          (PolynomialBasis.degree_polynomials b d hb n).le
        _ = _ := zero_add _
    have hlt : (C (d (n + 1)) * polynomials b d n).degree <
        ((C (b (n + 1) + d (n + 1)) - X) * polynomials b d (n + 1)).degree := by
      rw [hA]
      exact hB.trans_lt (by exact_mod_cast (show n < n + 2 by omega))
    rw [show n.succ + 1 = n + 2 by omega, polynomials_add_two,
      leadingCoeff_mul, leadingCoeff_C, leadingCoeff_sub_of_degree_lt hlt,
      leadingCoeff_mul, leadingCoeff_C_sub_X]
    ring

/-- Full leading coefficient product. Nonvanishing birth rates are precisely
the hypotheses already used to establish degree `n`. -/
theorem polynomials_leadingCoeff (b d : ℕ → ℝ)
    (hb : ∀ n, b n ≠ 0) (n : ℕ) :
    (polynomials b d n).leadingCoeff =
      (-1 : ℝ) ^ n * ∏ j ∈ Finset.range n, (b j)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [polynomials_leadingCoeff_succ b d hb, ih, pow_succ, Finset.prod_range_succ]
    ring

/-- Original and dual leading coefficient products in a single formula. The
active birth rate is `λ(j)` originally and `μ(j+1)` in the dual case. -/
theorem Q_leadingCoeff (R : Rates) (hR : PositiveRates R) (dual : Bool) (n : ℕ) :
    (Q R dual n).leadingCoeff =
      (-1 : ℝ) ^ n * ∏ j ∈ Finset.range n, ((activeRates R dual).birth j)⁻¹ := by
  apply polynomials_leadingCoeff
  intro j
  cases dual
  · exact ne_of_gt (hR.birth_nat_pos j)
  · exact ne_of_gt (hR.death_nat_succ_pos j)

/-- The packed quotient has this explicit finite product for either sequence. -/
theorem packedConstant_product (R : Rates) (hR : PositiveRates R) (dual : Bool)
    (k : ℕ) :
    packedConstant R dual k = ∏ i : Fin k,
      ((-1 : ℝ) ^ i.val * ∏ j ∈ Finset.range i.val, ((activeRates R dual).birth j)⁻¹) := by
  simp only [packedConstant, Q_leadingCoeff R hR dual]

@[simp] theorem Q_false_one_leadingCoeff (R : Rates) :
    (Q R false 1).leadingCoeff = -(R.birth 0)⁻¹ := by
  rw [Q_false_one, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C_sub_X]
  ring

@[simp] theorem Q_true_one_leadingCoeff (R : Rates) :
    (Q R true 1).leadingCoeff = -(R.death 1)⁻¹ := by
  rw [Q_true_one, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C_sub_X]
  ring

@[simp] theorem packedConstant_false_two (R : Rates) :
    packedConstant R false 2 = -(R.birth 0)⁻¹ := by
  rw [show 2 = 1 + 1 by rfl, packedConstant_succ, packedConstant_one,
    Q_false_one_leadingCoeff, one_mul]

@[simp] theorem packedConstant_true_two (R : Rates) :
    packedConstant R true 2 = -(R.death 1)⁻¹ := by
  rw [show 2 = 1 + 1 by rfl, packedConstant_succ, packedConstant_one,
    Q_true_one_leadingCoeff, one_mul]

                                                                           
                                                 
def scalar (R : Rates) (k : ℕ) : ℝ := (-R.birth 0) ^ (k.choose 2)

theorem scalar_succ (R : Rates) (k : ℕ) :
    scalar R (k + 1) = scalar R k * (-R.birth 0) ^ k := by
  unfold scalar
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm, pow_add]

                                                                          
                                                                     
theorem normalized_packedConstant_product (R : Rates) (hR : PositiveRates R)
    (dual : Bool) (k : ℕ) :
    scalar R k * packedConstant R dual k =
      ∏ i : Fin k, ∏ j ∈ Finset.range i.val,
        (R.birth 0 / (activeRates R dual).birth j) := by
  induction k with
  | zero => simp [scalar]
  | succ k ih =>
    rw [scalar_succ, packedConstant_succ, Q_leadingCoeff R hR dual,
      Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hs : (-R.birth 0) ^ k * (-1 : ℝ) ^ k = (R.birth 0) ^ k := by
      rw [← mul_pow]
      congr 1
      ring
    have hp : (R.birth 0) ^ k *
        (∏ j ∈ Finset.range k, ((activeRates R dual).birth j)⁻¹) =
        ∏ j ∈ Finset.range k, (R.birth 0 / (activeRates R dual).birth j) := by
      simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range]
    calc
      _ = (scalar R k * packedConstant R dual k) *
          (((-R.birth 0) ^ k * (-1 : ℝ) ^ k) *
            ∏ j ∈ Finset.range k, ((activeRates R dual).birth j)⁻¹) := by ring
      _ = _ := by rw [ih, hs, hp]

theorem normalized_packedConstant_pos (R : Rates) (hR : PositiveRates R)
    (dual : Bool) (k : ℕ) : 0 < scalar R k * packedConstant R dual k := by
  rw [normalized_packedConstant_product R hR dual]
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  apply div_pos (show 0 < R.birth 0 by simpa using hR.birth_nat_pos 0)
  cases dual
  · exact hR.birth_nat_pos j
  · exact hR.death_nat_succ_pos j

/-- Corrected packed harmonic polynomial from §7 (71),(72). This definition
makes no claim yet about the recursive interlacing harmonic function. -/
def normalizedPackedExtension (R : Rates) (dual : Bool) (k : ℕ) :
    MvPolynomial (Fin k) ℝ :=
  MvPolynomial.C (scalar R k) * packedExtension R dual k

@[simp] theorem eval_normalizedPackedExtension (R : Rates) (dual : Bool) {k : ℕ}
    (x : Fin k → ℝ) :
    MvPolynomial.eval x (normalizedPackedExtension R dual k) =
      scalar R k * packedConstant R dual k := by
  simp [normalizedPackedExtension]

/-- The polynomial extension has a strictly positive corrected value even at
collisions, including the all-zero spectral argument. -/
theorem eval_normalizedPackedExtension_pos (R : Rates) (hR : PositiveRates R)
    (dual : Bool) {k : ℕ} (x : Fin k → ℝ) :
    0 < MvPolynomial.eval x (normalizedPackedExtension R dual k) := by
  rw [eval_normalizedPackedExtension]
  exact normalized_packedConstant_pos R hR dual k

                                                                           
                                                             
theorem normalizedPackedExtension_false_two (R : Rates) (hR : PositiveRates R) :
    normalizedPackedExtension R false 2 = (1 : MvPolynomial (Fin 2) ℝ) := by
  simp only [normalizedPackedExtension, packedExtension, packedConstant_false_two,
    scalar, Nat.choose_self, pow_one, ← map_mul]
  rw [neg_mul_neg, mul_inv_cancel₀]
  · rfl
  · simpa using ne_of_gt (hR.birth_nat_pos 0)

/-- The same scalar is used in the dual formula; the first dual packed row
has the positive value `λ(0)/μ(1)`, rather than one. -/
theorem normalizedPackedExtension_true_two (R : Rates) :
    normalizedPackedExtension R true 2 =
      MvPolynomial.C (R.birth 0 / R.death 1) := by
  simp only [normalizedPackedExtension, packedExtension, packedConstant_true_two,
    scalar, Nat.choose_self, pow_one, ← map_mul, neg_mul_neg, div_eq_mul_inv]


end KM.PackedPolynomial
