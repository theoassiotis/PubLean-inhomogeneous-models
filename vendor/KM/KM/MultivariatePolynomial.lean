module

public import KM.PackedPolynomial
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Polynomial determinant quotients for arbitrary rows

For §7 (67),(68), the numerator is an actual multivariate determinant with
polynomial indices as rows and spectral variables as columns. Divisibility
by the Vandermonde is proved by collapsing pairs of variables. The quotient
is selected only after its polynomial existence has been proved.

The proof uses the Mathlib declarations
`MvPolynomial.induction_on`, `MvPolynomial.X_injective`, `RingHom.map_det`,
`Polynomial.hom_eval₂`, and `Matrix.det_vandermonde_ne_zero_iff`. There is no
reused theorem presupposing alternating-polynomial divisibility.
-/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace KM.MultivariatePolynomial
open MvPolynomial

section Algebra
variable {A : Type*} [CommRing A] {k : ℕ}

/-- Substitute `X i` for `X j`, keeping every other variable unchanged. -/
def collapse (i j : Fin k) : MvPolynomial (Fin k) A →+* MvPolynomial (Fin k) A :=
  eval₂Hom C fun l => X (if l = j then i else l)

@[simp] theorem collapse_C (i j : Fin k) (a : A) : collapse i j (C a) = C a := by
  simp [collapse]

@[simp] theorem collapse_X (i j l : Fin k) :
    collapse (A := A) i j (X l) = X (if l = j then i else l) := by
  simp [collapse]

/-- A polynomial and its restriction to `X j = X i` differ by a multiple of
`X j - X i`. This elementary division statement requires no domain hypothesis. -/
theorem difference_dvd_sub_collapse (i j : Fin k) (p : MvPolynomial (Fin k) A) :
    X j - X i ∣ p - collapse i j p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simpa only [map_add, show p + q - (collapse i j p + collapse i j q) =
      (p - collapse i j p) + (q - collapse i j q) by ring] using dvd_add hp hq
  | mul_X p l hp =>
    have hl : X j - X i ∣ (X l : MvPolynomial (Fin k) A) - collapse i j (X l) := by
      by_cases h : l = j
      · simp [h]
      · simp [h]
    have h := dvd_add (dvd_mul_of_dvd_left hp (X l))
      (dvd_mul_of_dvd_right hl (collapse i j p))
    convert h using 1
    simp only [map_mul]
    ring

theorem difference_dvd_of_collapse_zero (i j : Fin k) (p : MvPolynomial (Fin k) A)
    (hp : collapse i j p = 0) : X j - X i ∣ p := by
  simpa only [hp, sub_zero] using difference_dvd_sub_collapse i j p

variable [IsDomain A]

/-- Collapsing one ordered pair cannot annihilate the difference for another
ordered pair. The ordering removes the reversed-pair ambiguity. -/
theorem collapse_difference_ne_zero (i j a b : Fin k) (hij : i < j) (hab : a < b)
    (hne : (a, b) ≠ (i, j)) :
    collapse (A := A) i j (X b - X a) ≠ 0 := by
  rw [map_sub, collapse_X, collapse_X, sub_ne_zero]
  intro h
  have he := MvPolynomial.X_injective h
  by_cases ha : a = j
  · subst a
    have hb : b ≠ j := ne_of_gt hab
    simp only [ite_eq_right hb] at he
    subst b
    exact (lt_trans hij hab).false
  · by_cases hb : b = j
    · subst b
      simp only [ite_eq_right ha] at he
      subst a
      exact hne rfl
    · simp only [ite_eq_right hb, ite_eq_right ha] at he
      exact hab.ne he.symm

/-- Product divisibility, proved without a unique-factorization assumption:
after removing some pair factors, every remaining collision still annihilates
the quotient, because the removed factors stay nonzero at that collision. -/
theorem pair_product_dvd (s : Finset (Fin k × Fin k))
    (hs : ∀ a ∈ s, a.1 < a.2) (p : MvPolynomial (Fin k) A)
    (hp : ∀ a ∈ s, collapse a.1 a.2 p = 0) :
    (∏ a ∈ s, (X a.2 - X a.1)) ∣ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haord := hs a (Finset.mem_insert_self a s)
    obtain ⟨q, hq⟩ := ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))
      (fun b hb => hp b (Finset.mem_insert_of_mem hb))
    have hn : collapse a.1 a.2 (∏ b ∈ s, (X b.2 - X b.1)) ≠ (0 : MvPolynomial (Fin k) A) := by
      rw [map_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro b hb
      apply collapse_difference_ne_zero a.1 a.2 b.1 b.2 haord
        (hs b (Finset.mem_insert_of_mem hb))
      intro he
      have he' : b = a := Prod.ext (congrArg Prod.fst he) (congrArg Prod.snd he)
      exact ha (he' ▸ hb)
    have hz : collapse a.1 a.2 q = 0 := by
      have h := congrArg (collapse a.1 a.2) hq
      rw [hp a (Finset.mem_insert_self a s), map_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hn
    obtain ⟨r, hr⟩ := difference_dvd_of_collapse_zero a.1 a.2 q hz
    refine ⟨r, ?_⟩
    rw [hq, hr, Finset.prod_insert ha]
    ring

/-- The actual polynomial determinant numerator, in the paper's orientation. -/
def determinantPolynomial (p : Fin k → Polynomial A) : MvPolynomial (Fin k) A :=
  (Matrix.of fun i j : Fin k => (p i).eval₂ C (X j)).det

/-- The actual Vandermonde polynomial. -/
def vandermondePolynomial (A : Type*) [CommRing A] (k : ℕ) : MvPolynomial (Fin k) A :=
  (Matrix.vandermonde (X : Fin k → MvPolynomial (Fin k) A)).det

omit [IsDomain A] in
private theorem collapse_polynomial_eval (p : Polynomial A) (i j l : Fin k) :
    collapse i j (p.eval₂ C (X l)) =
      p.eval₂ C (X (if l = j then i else l)) := by
  rw [Polynomial.hom_eval₂, collapse_X]
  congr 1
  ext a
  simp

omit [IsDomain A] in
theorem collapse_determinantPolynomial (p : Fin k → Polynomial A)
    (i j : Fin k) (hij : i ≠ j) :
    collapse i j (determinantPolynomial p) = 0 := by
  rw [determinantPolynomial, RingHom.map_det]
  apply Matrix.det_zero_of_column_eq hij
  intro l
  simp [collapse_polynomial_eval, hij]

theorem vandermondePolynomial_dvd_determinantPolynomial (p : Fin k → Polynomial A) :
    vandermondePolynomial A k ∣ determinantPolynomial p := by
  classical
  let s := (Finset.univ : Finset (Fin k × Fin k)).filter fun a => a.1 < a.2
  have hd : (∏ a ∈ s, (X a.2 - X a.1 : MvPolynomial (Fin k) A)) ∣
      determinantPolynomial p := by
    apply pair_product_dvd s
    · intro a ha
      exact (Finset.mem_filter.mp ha).2
    · intro a ha
      exact collapse_determinantPolynomial p a.1 a.2
        (ne_of_lt (Finset.mem_filter.mp ha).2)
  convert hd using 1
  rw [vandermondePolynomial, Matrix.det_vandermonde]
  simp only [s, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp

/-- The proved polynomial quotient. Classical choice selects a witness to the
checked divisibility theorem, rather than to any assumed specification. -/
def extension (p : Fin k → Polynomial A) : MvPolynomial (Fin k) A :=
  Classical.choose (vandermondePolynomial_dvd_determinantPolynomial p)

theorem extension_spec (p : Fin k → Polynomial A) :
    determinantPolynomial p = vandermondePolynomial A k * extension p :=
  Classical.choose_spec (vandermondePolynomial_dvd_determinantPolynomial p)

theorem vandermondePolynomial_ne_zero : vandermondePolynomial A k ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.mpr MvPolynomial.X_injective

theorem extension_unique (p : Fin k → Polynomial A) (q : MvPolynomial (Fin k) A)
    (hq : determinantPolynomial p = vandermondePolynomial A k * q) :
    extension p = q := by
  apply mul_left_cancel₀ (vandermondePolynomial_ne_zero (A := A) (k := k))
  exact (extension_spec p).symm.trans hq

omit [IsDomain A] in
@[simp] theorem eval_determinantPolynomial (p : Fin k → Polynomial A) (x : Fin k → A) :
    MvPolynomial.eval x (determinantPolynomial p) =
      (Matrix.of fun i j => (p i).eval (x j)).det := by
  rw [determinantPolynomial, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.hom_eval₂]
  have hc : (MvPolynomial.eval x).comp C = RingHom.id A := by ext; simp
  rw [hc, MvPolynomial.eval_X, Polynomial.eval₂_id]

omit [IsDomain A] in
@[simp] theorem eval_vandermondePolynomial (x : Fin k → A) :
    MvPolynomial.eval x (vandermondePolynomial A k) = (Matrix.vandermonde x).det := by
  rw [vandermondePolynomial, RingHom.map_det]
  congr 1
  ext i j
  simp

/-- This cross-multiplied identity holds at every spectral tuple. -/
theorem eval_extension_spec (p : Fin k → Polynomial A) (x : Fin k → A) :
    (Matrix.of fun i j => (p i).eval (x j)).det =
      (Matrix.vandermonde x).det * MvPolynomial.eval x (extension p) := by
  have h := congrArg (MvPolynomial.eval x) (extension_spec p)
  simpa only [map_mul, eval_determinantPolynomial, eval_vandermondePolynomial] using h


omit [IsDomain A] in
/-- Evaluation into an arbitrary coefficient ring commutes with the symbolic
determinant. -/
theorem eval₂_determinantPolynomial {B : Type*} [CommRing B]
    (p : Fin k → Polynomial A) (f : A →+* B) (x : Fin k → B) :
    MvPolynomial.eval₂Hom f x (determinantPolynomial p) =
      (Matrix.of fun i j => (p i).eval₂ f (x j)).det := by
  rw [determinantPolynomial, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.hom_eval₂]
  have hc : (MvPolynomial.eval₂Hom f x).comp C = f := by ext; simp
  rw [hc]
  simp

omit [IsDomain A] in
theorem det_vandermonde_cons_zero (x : Fin k → A) :
    (Matrix.vandermonde (Fin.cons 0 x)).det =
      (∏ j : Fin k, x j) * (Matrix.vandermonde x).det := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, Matrix.vandermonde_apply, Fin.cons_zero,
      one_mul, Fin.succAbove_zero]
    simpa only [Matrix.submatrix, Matrix.of_apply, Matrix.vandermonde_apply, Fin.val_succ,
      Fin.cons_succ, pow_succ'] using Matrix.det_mul_column x (Matrix.vandermonde x)
  · intro j _ hj
    have hjval : j.val ≠ 0 := by
      intro hz
      exact hj (Fin.ext hz)
    simp [Matrix.vandermonde_apply, hjval]
  · simp

omit [IsDomain A] in
/-- Subtracting the first column before a Laplace expansion extracts one
factor of each remaining spectral variable. -/
theorem det_cons_add_mul (a : Fin (k + 1) → A) (x : Fin k → A)
    (q : Fin (k + 1) → Fin k → A) :
    (Matrix.of fun i => Fin.cons (a i) (fun j => a i + x j * q i j)).det =
      (∏ j : Fin k, x j) * ∑ i : Fin (k + 1),
        (-1 : A) ^ i.val * a i * (Matrix.of fun l j => q (i.succAbove l) j).det := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) A :=
    Matrix.of fun i => Fin.cons (a i) (fun j => a i + x j * q i j)
  let N : Matrix (Fin (k + 1)) (Fin (k + 1)) A :=
    Matrix.of fun i => Fin.cons (a i) (fun j => x j * q i j)
  have hMN : M.det = N.det := by
    rw [← Matrix.det_transpose M, ← Matrix.det_transpose N]
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const
      (Fin.cons 0 (fun _ : Fin k => (1 : A))) 0 (by simp)
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [M, N]
    · simp [M, N, add_comm]
  rw [show (Matrix.of fun i => Fin.cons (a i) (fun j => a i + x j * q i j)).det =
      M.det by rfl, hMN, Matrix.det_succ_column_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hm : N.submatrix i.succAbove Fin.succ =
      Matrix.of fun l j : Fin k => x j * q (i.succAbove l) j := by
    ext l j
    simp [N]
  have hd := Matrix.det_mul_row x (Matrix.of fun l j : Fin k => q (i.succAbove l) j)
  rw [hm]
  simpa only [N, Matrix.of_apply, Fin.cons_zero, mul_assoc, mul_comm, mul_left_comm] using
    congrArg (fun z => (-1 : A) ^ i.val * a i * z) hd

omit [IsDomain A] in
/-- Determinant recurrence at a zero first spectral variable. -/
theorem det_eval₂_cons_zero {B : Type*} [CommRing B]
    (p : Fin (k + 1) → Polynomial A) (f : A →+* B) (x : Fin k → B) :
    (Matrix.of fun i j : Fin (k + 1) => (p i).eval₂ f ((Fin.cons (0 : B) x : Fin (k + 1) → B) j)).det =
      (∏ j : Fin k, x j) * ∑ i : Fin (k + 1),
        (-1 : B) ^ i.val * f ((p i).coeff 0) *
          (Matrix.of fun l j => ((p (i.succAbove l)).divX).eval₂ f (x j)).det := by
  convert det_cons_add_mul (fun i => f ((p i).coeff 0)) x
    (fun i j => ((p i).divX).eval₂ f (x j)) using 2
  congr 1
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Polynomial.eval₂_at_zero]
  · have h := congrArg (fun q : Polynomial A => q.eval₂ f (x j))
      (Polynomial.X_mul_divX_add (p i))
    simpa only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_C, Fin.cons_succ, add_comm] using h.symm


omit [IsDomain A] in
@[simp] theorem eval₂_vandermondePolynomial {B : Type*} [CommRing B]
    (f : A →+* B) (x : Fin k → B) :
    MvPolynomial.eval₂Hom f x (vandermondePolynomial A k) = (Matrix.vandermonde x).det := by
  rw [vandermondePolynomial, RingHom.map_det]
  congr 1
  ext i j
  simp

/-- Set the first spectral variable to zero and relabel the remaining ones. -/
def zeroFirst : MvPolynomial (Fin (k + 1)) A →+* MvPolynomial (Fin k) A :=
  MvPolynomial.eval₂Hom C (Fin.cons 0 X)

/-- The polynomial quotient's restriction to the first coordinate hyperplane.
This identity is proved by extracting the explicit variable factors, without
any division by a spectral value. -/
theorem zeroFirst_extension (p : Fin (k + 1) → Polynomial A) :
    zeroFirst (extension p) = ∑ i : Fin (k + 1),
      C ((-1 : A) ^ i.val * (p i).coeff 0) *
        extension (fun l : Fin k => (p (i.succAbove l)).divX) := by
  have hn : zeroFirst (determinantPolynomial p) =
      (∏ j : Fin k, (X j : MvPolynomial (Fin k) A)) * ∑ i : Fin (k + 1),
        C ((-1 : A) ^ i.val * (p i).coeff 0) *
          determinantPolynomial (fun l : Fin k => (p (i.succAbove l)).divX) := by
    rw [zeroFirst, eval₂_determinantPolynomial]
    simpa only [map_mul, map_pow, map_neg, map_one, determinantPolynomial] using
      det_eval₂_cons_zero p (C : A →+* MvPolynomial (Fin k) A) X
  have hv : zeroFirst (vandermondePolynomial A (k + 1)) =
      (∏ j : Fin k, (X j : MvPolynomial (Fin k) A)) * vandermondePolynomial A k := by
    rw [zeroFirst, eval₂_vandermondePolynomial, det_vandermonde_cons_zero]
    rfl
  let D : MvPolynomial (Fin k) A := (∏ j : Fin k, X j) * vandermondePolynomial A k
  have hD : D ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun j _ => MvPolynomial.X_ne_zero j)
    vandermondePolynomial_ne_zero
  apply mul_left_cancel₀ hD
  have h := congrArg (zeroFirst (A := A) (k := k)) (extension_spec p)
  rw [map_mul, hn, hv] at h
  calc
    D * zeroFirst (extension p) =
        (∏ j : Fin k, (X j : MvPolynomial (Fin k) A)) * ∑ i : Fin (k + 1),
          C ((-1 : A) ^ i.val * (p i).coeff 0) *
            determinantPolynomial (fun l : Fin k => (p (i.succAbove l)).divX) := h.symm
    _ = D * ∑ i : Fin (k + 1),
          C ((-1 : A) ^ i.val * (p i).coeff 0) *
            extension (fun l : Fin k => (p (i.succAbove l)).divX) := by
      simp only [extension_spec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [D]
      ring


/-- The quotient is symmetric in its spectral variables. Numerator and
Vandermonde acquire the same permutation sign, which cancels in the domain. -/
theorem extension_isSymmetric (p : Fin k → Polynomial A) :
    MvPolynomial.IsSymmetric (extension p) := by
  intro e
  have he : (MvPolynomial.rename e : MvPolynomial (Fin k) A →ₐ[A]
      MvPolynomial (Fin k) A).toRingHom =
        MvPolynomial.eval₂Hom C (fun j => X (e j)) := by
    apply MvPolynomial.ringHom_ext <;> intro a <;> simp
  have hn : MvPolynomial.rename e (determinantPolynomial p) =
      (e.sign : MvPolynomial (Fin k) A) * determinantPolynomial p := by
    change (MvPolynomial.rename e).toRingHom _ = _
    rw [he, eval₂_determinantPolynomial]
    exact Matrix.det_permute' e (Matrix.of fun i j => (p i).eval₂ C (X j))
  have hv : MvPolynomial.rename e (vandermondePolynomial A k) =
      (e.sign : MvPolynomial (Fin k) A) * vandermondePolynomial A k := by
    change (MvPolynomial.rename e).toRingHom _ = _
    rw [he, eval₂_vandermondePolynomial]
    exact Matrix.det_permute e (Matrix.vandermonde X)
  have hs : (e.sign : MvPolynomial (Fin k) A) ≠ 0 := by
    rcases Int.units_eq_one_or e.sign with h | h <;> simp [h]
  apply mul_left_cancel₀ (mul_ne_zero hs vandermondePolynomial_ne_zero)
  have h := congrArg (MvPolynomial.rename e) (extension_spec p)
  rw [hn, map_mul, hv, extension_spec] at h
  simpa only [mul_assoc] using h.symm

/-- The confluent value at the all-zero tuple is the determinant of the first
`k` coefficients. In particular no analytic limit and no totalized `0/0`
value is used to define or prove this evaluation. -/
theorem eval_zero_extension (p : Fin k → Polynomial A) :
    MvPolynomial.eval (fun _ => 0) (extension p) =
      (Matrix.of fun i j : Fin k => (p i).coeff j.val).det := by
  induction k with
  | zero =>
    have he : extension p = 1 := extension_unique p 1 (by
      simp [determinantPolynomial, vandermondePolynomial])
    simp [he]
  | succ k ih =>
    have hc : (MvPolynomial.eval (fun _ : Fin k => (0 : A))).comp zeroFirst =
        MvPolynomial.eval (fun _ : Fin (k + 1) => (0 : A)) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [zeroFirst]
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j <;> simp [zeroFirst]
    have hr := congrArg (MvPolynomial.eval (fun _ : Fin k => (0 : A)))
      (zeroFirst_extension p)
    rw [← RingHom.comp_apply, hc] at hr
    rw [hr, Matrix.det_succ_column_zero]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih]
    congr 1
    congr 1
    ext l j
    simp [Polynomial.coeff_divX]


end Algebra
section Field
variable {A : Type*} [Field A] {k : ℕ}

/-- Division is used only where the Vandermonde is nonzero. -/
theorem eval_extension_agrees (p : Fin k → Polynomial A) (x : Fin k → A)
    (hx : Function.Injective x) :
    MvPolynomial.eval x (extension p) =
      (Matrix.of fun i j => (p i).eval (x j)).det / (Matrix.vandermonde x).det := by
  rw [eval_extension_spec, mul_div_cancel_left₀]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hx

end Field

/-- The polynomial extension of the quotient in §7 (67),(68), for any row.
No ordering of the row or positivity of the rates is needed for existence. -/
def QExtension (R : Rates) (dual : Bool) {k : ℕ} (ν : Fin k → ℕ) : MvPolynomial (Fin k) ℝ :=
  extension fun i => Q R dual (ν i)

theorem eval_QExtension_agrees (R : Rates) (dual : Bool) {k : ℕ}
    (ν : Fin k → ℕ) (x : Fin k → ℝ) (hx : Function.Injective x) :
    MvPolynomial.eval x (QExtension R dual ν) = PackedPolynomial.quotient R dual ν x :=
  eval_extension_agrees (fun i => Q R dual (ν i)) x hx

theorem QExtension_isSymmetric (R : Rates) (dual : Bool) {k : ℕ} (ν : Fin k → ℕ) :
    MvPolynomial.IsSymmetric (QExtension R dual ν) :=
  extension_isSymmetric (fun i => Q R dual (ν i))

/-- The all-zero argument in §7 (67),(68) has the genuine confluent value
obtained from polynomial coefficients. -/
theorem eval_zero_QExtension (R : Rates) (dual : Bool) {k : ℕ} (ν : Fin k → ℕ) :
    MvPolynomial.eval (fun _ => 0) (QExtension R dual ν) =
      (Matrix.of fun i j : Fin k => (Q R dual (ν i)).coeff j.val).det :=
  eval_zero_extension (fun i => Q R dual (ν i))

/-- For the packed row, the general construction agrees as a polynomial with
the independently proved constant extension. -/
theorem QExtension_packed (R : Rates) (hR : PositiveRates R) (dual : Bool) (k : ℕ) :
    QExtension R dual (Fin.val : Fin k → ℕ) = PackedPolynomial.packedExtension R dual k := by
  apply extension_unique
  exact PackedPolynomial.packed_polynomial_determinant R hR dual k

                                                                          
                                             
def normalizedQExtension (R : Rates) (dual : Bool) {k : ℕ} (ν : Fin k → ℕ) :
    MvPolynomial (Fin k) ℝ :=
  MvPolynomial.C (PackedPolynomial.scalar R k) * QExtension R dual ν

theorem eval_normalizedQExtension_agrees (R : Rates) (dual : Bool) {k : ℕ}
    (ν : Fin k → ℕ) (x : Fin k → ℝ) (hx : Function.Injective x) :
    MvPolynomial.eval x (normalizedQExtension R dual ν) =
      PackedPolynomial.scalar R k * PackedPolynomial.quotient R dual ν x := by
  simp only [normalizedQExtension, map_mul, MvPolynomial.eval_C,
    eval_QExtension_agrees R dual ν x hx]

theorem eval_zero_normalizedQExtension (R : Rates) (dual : Bool) {k : ℕ}
    (ν : Fin k → ℕ) :
    MvPolynomial.eval (fun _ => 0) (normalizedQExtension R dual ν) =
      PackedPolynomial.scalar R k *
        (Matrix.of fun i j : Fin k => (Q R dual (ν i)).coeff j.val).det := by
  simp only [normalizedQExtension, map_mul, MvPolynomial.eval_C, eval_zero_QExtension]

theorem normalizedQExtension_packed (R : Rates) (hR : PositiveRates R)
    (dual : Bool) (k : ℕ) :
    normalizedQExtension R dual (Fin.val : Fin k → ℕ) =
      PackedPolynomial.normalizedPackedExtension R dual k := by
  rw [normalizedQExtension, QExtension_packed R hR dual]
  rfl


end KM.MultivariatePolynomial
