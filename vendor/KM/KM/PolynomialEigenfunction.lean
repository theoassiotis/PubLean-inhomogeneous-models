module

public import KM.HarmonicPolynomialIdentification
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Finite-generator polynomial eigenfunctions

Source §7 Proposition 7.2 and Remark 7.3. The downward value at site zero
is zero in both parities. Its original rate is zero by reflection; its dual
rate is the positive killing rate λ(0). In particular saturated natural
subtraction is never interpreted as a reflecting dual boundary.

The proof uses the Mathlib identities
`Matrix.cramer_transpose_apply`, `Matrix.cramer_eq_adjugate_mulVec`, and
`Matrix.adjugate_mul`. These identities require a commutative ring, without
invertibility. The polynomial recurrence and quotient divisibility are the
project's checked concrete algebra; no eigenfunction specification is assumed.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
open Polynomial
namespace KM.PolynomialEigenfunction
open MultivariatePolynomial

/-- The polynomial at the state below zero is the cemetery value zero. -/
def lowerPolynomial (R : Rates) (dual : Bool) : ℕ → Polynomial ℝ
  | 0 => 0
  | n + 1 => Q R dual n

/-- The genuine one-particle recurrence in generator form, including killing
at the dual wall. -/
theorem oneParticle_polynomial {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (n : ℕ) :
    C ((activeRates R dual).birth n) * (Q R dual (n + 1) - Q R dual n) +
      C ((activeRates R dual).death n) * (lowerPolynomial R dual n - Q R dual n) =
        -X * Q R dual n := by
  cases n with
  | zero =>
    cases dual
    · have h := Q_false_initial hR hL
      simp only [activeRates, Bool.false_eq_true, ite_false, Nat.cast_zero,
        lowerPolynomial, Q_zero, hR.2.2 hL, map_zero, zero_mul, mul_one]
      linear_combination h
    · have h := Q_true_initial hR
      rw [map_add] at h
      simp only [activeRates, ite_true, dualRates, Nat.cast_zero, zero_add,
        lowerPolynomial, Q_zero, zero_sub, mul_one]
      linear_combination h
  | succ n =>
    cases dual
    · have h := Q_false_recurrence hR n
      rw [map_add] at h
      simp only [activeRates, Bool.false_eq_true, ite_false, lowerPolynomial,
        Nat.cast_add, Nat.cast_one]
      linear_combination h
    · have h := Q_true_recurrence hR n
      rw [map_add] at h
      simp only [activeRates, ite_true, dualRates, lowerPolynomial,
        Nat.cast_add, Nat.cast_one]
      simpa [add_assoc] using (show
        C (R.death ((n : ℤ) + 2)) * (Q R true (n + 2) - Q R true (n + 1)) +
          C (R.birth ((n : ℤ) + 1)) * (Q R true n - Q R true (n + 1)) =
            -X * Q R true (n + 1) by linear_combination h)

section Determinant
variable {A : Type*} [CommRing A] {k : ℕ}

/-- A replaced-row determinant expressed through the actual adjugate. -/
theorem det_updateRow_eq_adjugate (M : Matrix (Fin k) (Fin k) A)
    (i : Fin k) (v : Fin k → A) :
    (M.updateRow i v).det = ∑ j : Fin k, M.adjugate j i * v j := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec]
  simp only [Matrix.mulVec, dotProduct, ← Matrix.adjugate_transpose, Matrix.transpose_apply]

/-- Multiplying one row entrywise by spectral coordinates and summing over
all replaced rows multiplies the determinant by their coordinate sum. -/
theorem sum_det_updateRow_mul (M : Matrix (Fin k) (Fin k) A) (u : Fin k → A) :
    (∑ i : Fin k, (M.updateRow i (fun j => u j * M i j)).det) =
      (∑ j : Fin k, u j) * M.det := by
  simp only [det_updateRow_eq_adjugate]
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have h := congrArg (fun N : Matrix (Fin k) (Fin k) A => N j j) (Matrix.adjugate_mul M)
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  calc
    (∑ i : Fin k, M.adjugate j i * (u j * M i j)) =
        u j * ∑ i : Fin k, M.adjugate j i * M i j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [h]

theorem det_updateRow_sub (M : Matrix (Fin k) (Fin k) A) (i : Fin k)
    (v w : Fin k → A) :
    (M.updateRow i (v - w)).det = (M.updateRow i v).det - (M.updateRow i w).det := by
  rw [show v - w = v + (-1 : A) • w by ext; simp [sub_eq_add_neg],
    Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  ring

/-- Row multilinearity applied to a birth/death generator action. -/
theorem det_updateRow_action (M : Matrix (Fin k) (Fin k) A) (i : Fin k)
    (b d : A) (v w : Fin k → A) :
    (M.updateRow i (b • (v - M i) + d • (w - M i))).det =
      b * ((M.updateRow i v).det - M.det) +
        d * ((M.updateRow i w).det - M.det) := by
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
    det_updateRow_sub, det_updateRow_sub, Matrix.updateRow_eq_self]

end Determinant

/-- Raise one particle by one natural site. -/
def upRow {k : ℕ} (ν : Fin k → ℕ) (i : Fin k) : Fin k → ℕ :=
  Function.update ν i (ν i + 1)

/-- The predecessor row is used only when the selected particle is positive.
Every action below explicitly assigns zero to a downward jump from zero. -/
def downRow {k : ℕ} (ν : Fin k → ℕ) (i : Fin k) : Fin k → ℕ :=
  Function.update ν i (ν i - 1)

/-- Finite coordinate generator on multivariate-polynomial-valued row functions. -/
def polynomialGenerator (R : Rates) (dual : Bool) {k : ℕ}
    (F : (Fin k → ℕ) → MvPolynomial (Fin k) ℝ) (ν : Fin k → ℕ) : MvPolynomial (Fin k) ℝ :=
  ∑ i : Fin k,
    (MvPolynomial.C ((activeRates R dual).birth (ν i)) * (F (upRow ν i) - F ν) +
      MvPolynomial.C ((activeRates R dual).death (ν i)) *
        ((if ν i = 0 then 0 else F (downRow ν i)) - F ν))

theorem polynomialGenerator_const_mul (R : Rates) (dual : Bool) {k : ℕ}
    (c : MvPolynomial (Fin k) ℝ) (F : (Fin k → ℕ) → MvPolynomial (Fin k) ℝ)
    (ν : Fin k → ℕ) :
    polynomialGenerator R dual (fun ρ => c * F ρ) ν = c * polynomialGenerator R dual F ν := by
  simp only [polynomialGenerator, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : ν i = 0 <;> simp only [h, ite_true, ite_false] <;> ring

/-- The actual polynomial numerator matrix, with particle indices as rows. -/
def polynomialMatrix (R : Rates) (dual : Bool) {k : ℕ} (ν : Fin k → ℕ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Fin k) ℝ) :=
  Matrix.of fun i j => (Q R dual (ν i)).eval₂ MvPolynomial.C (MvPolynomial.X j)

def numerator (R : Rates) (dual : Bool) {k : ℕ} (ν : Fin k → ℕ) : MvPolynomial (Fin k) ℝ :=
  (polynomialMatrix R dual ν).det

theorem numerator_spec (R : Rates) (dual : Bool) {k : ℕ} (ν : Fin k → ℕ) :
    numerator R dual ν = vandermondePolynomial ℝ k * QExtension R dual ν :=
  extension_spec (fun i => Q R dual (ν i))

theorem numerator_update (R : Rates) (dual : Bool) {k : ℕ} (ν : Fin k → ℕ)
    (i : Fin k) (m : ℕ) :
    numerator R dual (Function.update ν i m) =
      ((polynomialMatrix R dual ν).updateRow i
        (fun j => (Q R dual m).eval₂ MvPolynomial.C (MvPolynomial.X j))).det := by
  unfold numerator
  congr 1
  ext l j
  by_cases h : l = i
  · subst l
    simp [polynomialMatrix]
  · simp [polynomialMatrix, Matrix.updateRow_apply, Function.update_apply, h]

theorem determinant_lowerRow (R : Rates) (dual : Bool) {k : ℕ} (ν : Fin k → ℕ) (i : Fin k) :
    ((polynomialMatrix R dual ν).updateRow i
      (fun j => (lowerPolynomial R dual (ν i)).eval₂ MvPolynomial.C (MvPolynomial.X j))).det =
      if ν i = 0 then 0 else numerator R dual (downRow ν i) := by
  cases hi : ν i with
  | zero =>
    simp only [lowerPolynomial, Polynomial.eval₂_zero, ite_true]
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp
  | succ m =>
    rw [ite_eq_right (by omega), lowerPolynomial, ← numerator_update]
    congr 1
    funext l
    simp [downRow, hi]

/-- The numerator determinant eigenrelation; no chamber restriction or
spectral-variable injectivity is needed. -/
theorem numerator_eigenrelation {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) {k : ℕ} (ν : Fin k → ℕ) :
    polynomialGenerator R dual (numerator R dual) ν =
      -(∑ j : Fin k, MvPolynomial.X j) * numerator R dual ν := by
  let M := polynomialMatrix R dual ν
  have hrow (i : Fin k) :
      (MvPolynomial.C ((activeRates R dual).birth (ν i)) : MvPolynomial (Fin k) ℝ) •
        ((fun j => (Q R dual (ν i + 1)).eval₂ MvPolynomial.C (MvPolynomial.X j)) - M i) +
      (MvPolynomial.C ((activeRates R dual).death (ν i)) : MvPolynomial (Fin k) ℝ) •
        ((fun j => (lowerPolynomial R dual (ν i)).eval₂ MvPolynomial.C (MvPolynomial.X j)) - M i) =
        (fun j => -MvPolynomial.X j * M i j) := by
    funext j
    have h := congrArg (fun p : Polynomial ℝ => p.eval₂ MvPolynomial.C (MvPolynomial.X j))
      (oneParticle_polynomial hR hL dual (ν i))
    simpa only [M, polynomialMatrix, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_C, eval₂_sub, eval₂_neg,
      eval₂_X] using h
  have hi (i : Fin k) :
      MvPolynomial.C ((activeRates R dual).birth (ν i)) *
          (numerator R dual (upRow ν i) - numerator R dual ν) +
        MvPolynomial.C ((activeRates R dual).death (ν i)) *
          ((if ν i = 0 then 0 else numerator R dual (downRow ν i)) - numerator R dual ν) =
      (M.updateRow i (fun j => -MvPolynomial.X j * M i j)).det := by
    rw [← hrow i, det_updateRow_action, determinant_lowerRow, ← numerator_update]
    rfl
  calc
    polynomialGenerator R dual (numerator R dual) ν =
        ∑ i : Fin k, (M.updateRow i (fun j => -MvPolynomial.X j * M i j)).det := by
      exact Finset.sum_congr rfl (fun i _ => hi i)
    _ = (∑ j : Fin k, -MvPolynomial.X j) * M.det :=
      sum_det_updateRow_mul M (fun j => -MvPolynomial.X j)
    _ = _ := by rw [Finset.sum_neg_distrib]; rfl

/-- The genuine multivariate quotient is an eigenfunction of the finite
coordinate generator. Cancellation takes place in the polynomial domain,
not by division at a spectral tuple. -/
theorem QExtension_eigenrelation {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) {k : ℕ} (ν : Fin k → ℕ) :
    polynomialGenerator R dual (QExtension R dual) ν =
      -(∑ j : Fin k, MvPolynomial.X j) * QExtension R dual ν := by
  have he : (numerator R dual : (Fin k → ℕ) → MvPolynomial (Fin k) ℝ) =
      (fun ρ => vandermondePolynomial ℝ k * QExtension R dual ρ) :=
    funext (numerator_spec R dual)
  have h := numerator_eigenrelation hR hL dual ν
  rw [he, polynomialGenerator_const_mul] at h
  apply mul_left_cancel₀ (vandermondePolynomial_ne_zero (A := ℝ) (k := k))
  exact h.trans (by ring)

                                                                    
theorem normalizedQExtension_eigenrelation {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) {k : ℕ} (ν : Fin k → ℕ) :
    polynomialGenerator R dual (normalizedQExtension R dual) ν =
      -(∑ j : Fin k, MvPolynomial.X j) * normalizedQExtension R dual ν := by
  change polynomialGenerator R dual
    (fun ρ => MvPolynomial.C (PackedPolynomial.scalar R k) * QExtension R dual ρ) ν = _
  rw [polynomialGenerator_const_mul, QExtension_eigenrelation hR hL dual ν]
  dsimp [normalizedQExtension]
  ring


/-- Finite real generator with an explicit cemetery value at the wall. -/
def generator (R : Rates) (dual : Bool) {k : ℕ} (f : (Fin k → ℕ) → ℝ) (ν : Fin k → ℕ) : ℝ :=
  ∑ i : Fin k,
    ((activeRates R dual).birth (ν i) * (f (upRow ν i) - f ν) +
      (activeRates R dual).death (ν i) * ((if ν i = 0 then 0 else f (downRow ν i)) - f ν))

theorem eval_polynomialGenerator (R : Rates) (dual : Bool) {k : ℕ}
    (F : (Fin k → ℕ) → MvPolynomial (Fin k) ℝ) (ν : Fin k → ℕ) (x : Fin k → ℝ) :
    MvPolynomial.eval x (polynomialGenerator R dual F ν) =
      generator R dual (fun ρ => MvPolynomial.eval x (F ρ)) ν := by
  simp only [polynomialGenerator, generator, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : ν i = 0 <;>
    simp only [map_add, map_mul, map_sub, MvPolynomial.eval_C, h, ite_true, ite_false, map_zero]

/-- Evaluated eigenrelation at every spectral tuple, including collisions. -/
theorem normalizedQExtension_evaluation_eigenrelation {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) {k : ℕ} (ν : Fin k → ℕ) (x : Fin k → ℝ) :
    generator R dual (fun ρ => MvPolynomial.eval x (normalizedQExtension R dual ρ)) ν =
      -(∑ j : Fin k, x j) * MvPolynomial.eval x (normalizedQExtension R dual ν) := by
  have h := congrArg (MvPolynomial.eval x) (normalizedQExtension_eigenrelation hR hL dual ν)
  simpa only [eval_polynomialGenerator, map_mul, map_neg, map_sum, MvPolynomial.eval_X] using h

/-- Polynomial harmonicity at the confluent all-zero argument. -/
theorem value_generator_zero {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) {k : ℕ} (ν : Fin k → ℕ) :
    generator R dual (PolynomialBranching.value R dual) ν = 0 := by
  change generator R dual (fun ρ => MvPolynomial.eval (fun _ => 0)
    (normalizedQExtension R dual ρ)) ν = 0
  simpa only [Finset.sum_const_zero, neg_zero, zero_mul] using
    normalizedQExtension_evaluation_eigenrelation hR hL dual ν (fun _ => 0)

/-- A repeated particle index gives an actual zero numerator determinant. -/
theorem numerator_eq_zero_of_collision (R : Rates) (dual : Bool) {k : ℕ}
    (ν : Fin k → ℕ) (i j : Fin k) (hij : i ≠ j) (hν : ν i = ν j) :
    numerator R dual ν = 0 := by
  apply Matrix.det_zero_of_row_eq hij
  funext l
  simp [polynomialMatrix, hν]

theorem QExtension_eq_zero_of_collision (R : Rates) (dual : Bool) {k : ℕ}
    (ν : Fin k → ℕ) (i j : Fin k) (hij : i ≠ j) (hν : ν i = ν j) :
    QExtension R dual ν = 0 := by
  apply mul_left_cancel₀ (vandermondePolynomial_ne_zero (A := ℝ) (k := k))
  rw [mul_zero, ← numerator_spec]
  exact numerator_eq_zero_of_collision R dual ν i j hij hν

theorem value_eq_zero_of_not_injective (R : Rates) (dual : Bool) {k : ℕ}
    (ν : Fin k → ℕ) (hν : ¬ Function.Injective ν) : PolynomialBranching.value R dual ν = 0 := by
  obtain ⟨i, j, he, hn⟩ : ∃ i j, ν i = ν j ∧ i ≠ j := by
    by_contra he
    apply hν
    intro i j hi
    by_contra hn
    exact he ⟨i, j, hi, hn⟩
  simp only [PolynomialBranching.value, normalizedQExtension,
    QExtension_eq_zero_of_collision R dual ν i j hn he, mul_zero, map_zero]

/-- A single upward nearest-neighbor move of a strict natural row either
remains strict or creates a collision; it cannot jump across another particle. -/
theorem upRow_strictMono_of_injective {k : ℕ} {ν : Fin k → ℕ} (hν : StrictMono ν)
    (i : Fin k) (hi : Function.Injective (upRow ν i)) : StrictMono (upRow ν i) := by
  intro l m hlm
  by_cases hl : l = i
  · subst l
    have hm : m ≠ i := hlm.ne'
    have hb := hν hlm
    have hn := hi.ne hlm.ne
    simp only [upRow, Function.update_self, Function.update_of_ne hm] at hn ⊢
    omega
  · by_cases hm : m = i
    · subst m
      simpa only [upRow, Function.update_self, Function.update_of_ne hl] using
        (hν hlm).trans (Nat.lt_succ_self (ν i))
    · simpa only [upRow, Function.update_of_ne hl, Function.update_of_ne hm] using hν hlm

/-- The downward nearest-neighbor move has the same collision property.
The wall is handled separately by the zero branch in `generator`. -/
theorem downRow_strictMono_of_injective {k : ℕ} {ν : Fin k → ℕ} (hν : StrictMono ν)
    (i : Fin k) (hi : Function.Injective (downRow ν i)) : StrictMono (downRow ν i) := by
  intro l m hlm
  by_cases hl : l = i
  · subst l
    have hm : m ≠ i := hlm.ne'
    have hb := hν hlm
    simp only [downRow, Function.update_self, Function.update_of_ne hm]
    omega
  · by_cases hm : m = i
    · subst m
      have hb := hν hlm
      have hn := hi.ne hlm.ne
      simp only [downRow, Function.update_self, Function.update_of_ne hl] at hn ⊢
      omega
    · simpa only [downRow, Function.update_of_ne hl, Function.update_of_ne hm] using hν hlm


theorem eval_normalizedQExtension_eq_zero_of_not_injective (R : Rates) (dual : Bool)
    {k : ℕ} (ν : Fin k → ℕ) (hν : ¬ Function.Injective ν) (x : Fin k → ℝ) :
    MvPolynomial.eval x (normalizedQExtension R dual ν) = 0 := by
  obtain ⟨i, j, he, hn⟩ : ∃ i j, ν i = ν j ∧ i ≠ j := by
    by_contra he
    apply hν
    intro i j hi
    by_contra hn
    exact he ⟨i, j, hi, hn⟩
  simp only [normalizedQExtension, QExtension_eq_zero_of_collision R dual ν i j hn he,
    mul_zero, map_zero]

/-- Extend a chamber function by zero on nonchamber rows. -/
def chamberExtension {k : ℕ} (f : LinkIntertwining.NatOrdered k → ℝ) (ν : Fin k → ℕ) : ℝ :=
  if h : StrictMono ν then f ⟨ν, h⟩ else 0

@[simp] theorem chamberExtension_apply {k : ℕ} (f : LinkIntertwining.NatOrdered k → ℝ)
    (ν : LinkIntertwining.NatOrdered k) : chamberExtension f ν.val = f ν := by
  simp [chamberExtension, ν.property]

/-- Finite killed-chamber generator: collision moves have value zero, and
downward moves from zero have the explicit cemetery value in `generator`. -/
def killedGenerator (R : Rates) (dual : Bool) {k : ℕ}
    (f : LinkIntertwining.NatOrdered k → ℝ) (ν : LinkIntertwining.NatOrdered k) : ℝ :=
  generator R dual (chamberExtension f) ν.val

/-- Restriction of the polynomial eigenrelation to the killed strict chamber.
Nearest-neighbor moves that leave the chamber are proved collisions, and
their determinant values are proved zero. -/
theorem killedGenerator_evaluation_eigenrelation {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) {k : ℕ}
    (ν : LinkIntertwining.NatOrdered k) (x : Fin k → ℝ) :
    killedGenerator R dual (fun ρ => MvPolynomial.eval x (normalizedQExtension R dual ρ.val)) ν =
      -(∑ j : Fin k, x j) * MvPolynomial.eval x (normalizedQExtension R dual ν.val) := by
  let F : (Fin k → ℕ) → ℝ := fun ρ => MvPolynomial.eval x (normalizedQExtension R dual ρ)
  have hu (i : Fin k) : chamberExtension (fun ρ => F ρ.val) (upRow ν.val i) = F (upRow ν.val i) := by
    by_cases h : StrictMono (upRow ν.val i)
    · simp [chamberExtension, h]
    · simp only [chamberExtension, dite_eq_right h]
      symm
      exact eval_normalizedQExtension_eq_zero_of_not_injective R dual _
        (fun hi => h (upRow_strictMono_of_injective ν.property i hi)) x
  have hd (i : Fin k) : chamberExtension (fun ρ => F ρ.val) (downRow ν.val i) = F (downRow ν.val i) := by
    by_cases h : StrictMono (downRow ν.val i)
    · simp [chamberExtension, h]
    · simp only [chamberExtension, dite_eq_right h]
      symm
      exact eval_normalizedQExtension_eq_zero_of_not_injective R dual _
        (fun hi => h (downRow_strictMono_of_injective ν.property i hi)) x
  have he : killedGenerator R dual (fun ρ => F ρ.val) ν = generator R dual F ν.val := by
    simp only [killedGenerator, generator]
    apply Finset.sum_congr rfl
    intro i _
    rw [hu i, hd i, chamberExtension_apply]
  rw [he]
  exact normalizedQExtension_evaluation_eigenrelation hR hL dual ν.val x

/-- The actual confluent polynomial value is harmonic for the finite killed
coordinate generator on the strict natural chamber. -/
theorem value_killedGenerator_zero {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) {k : ℕ}
    (ν : LinkIntertwining.NatOrdered k) :
    killedGenerator R dual (fun ρ => PolynomialBranching.value R dual ρ.val) ν = 0 := by
  change killedGenerator R dual (fun ρ => MvPolynomial.eval (fun _ => 0)
    (normalizedQExtension R dual ρ.val)) ν = 0
  simpa only [Finset.sum_const_zero, neg_zero, zero_mul] using
    killedGenerator_evaluation_eigenrelation hR hL dual ν (fun _ => 0)

/-- The already defined recursive source harmonic function, expressed on the
natural chamber through the proved half-line carrier equivalence. -/
def actualHarmonic (R : Rates) (hL : R.lattice = .halfLine) (dual : Bool) (n : ℕ)
    (ν : LinkIntertwining.NatOrdered (n + 1)) : ℝ :=
  if dual then RecursiveHarmonic.dual R hL n (HalfLineChambers.sourceOrdered R hL ν)
  else RecursiveHarmonic.original R hL n (HalfLineChambers.sourceOrdered R hL ν)

theorem actualHarmonic_eq_value {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (n : ℕ)
    (ν : LinkIntertwining.NatOrdered (n + 1)) :
    actualHarmonic R hL dual n ν = PolynomialBranching.value R dual ν.val := by
  cases dual
  · exact (HarmonicPolynomialIdentification.sourceOrdered_identification hR hL n).1 ν
  · exact (HarmonicPolynomialIdentification.sourceOrdered_identification hR hL n).2 ν

/-- Finite-generator harmonicity of the actual recursively constructed source
harmonic function. No bounded-rate or spectral-measure assumption is used. -/
theorem actualHarmonic_killedGenerator_zero {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (dual : Bool) (n : ℕ)
    (ν : LinkIntertwining.NatOrdered (n + 1)) :
    killedGenerator R dual (actualHarmonic R hL dual n) ν = 0 := by
  have he : actualHarmonic R hL dual n =
      (fun ρ : LinkIntertwining.NatOrdered (n + 1) => PolynomialBranching.value R dual ρ.val) :=
    funext (actualHarmonic_eq_value hR hL dual n)
  rw [he]
  exact value_killedGenerator_zero hR hL dual ν


end KM.PolynomialEigenfunction
