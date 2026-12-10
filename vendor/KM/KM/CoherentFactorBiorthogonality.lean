module

public import KM.PolynomialMultiplierTaylor
public import KM.CoherentFactorKernelAlgebra
public import Mathlib.LinearAlgebra.Basis.Basic

/-! The same-level biorthogonality sums of Lemma 10.2 use precisely the
signed spectral rows of (79) and (80) and the local coefficients of (94)
and (95). Taylor series cancellation takes place at zero. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Polynomial
open scoped BigOperators
namespace KM.CoherentFactorBiorthogonality
open CoherentFactorKernel PolynomialMultiplierTransfers SpectralCoefficients
open HeatRemainderExpansion

private theorem reciprocal_cancel_coeff (t : ℝ) (p : Polynomial ℝ) (hp : p.eval 0 ≠ 0)
    (r s : ℕ) :
    (∑ a ∈ Finset.range (s+1),
      reciprocalCoeff t p (s-a) * multiplierCoeff t (X^r*p) a) =
      if s = r then 1 else 0 := by
  have hshift : multiplierSeries t (X^r*p) = PowerSeries.X ^ r * multiplierSeries t p := by
    apply PowerSeries.ext
    intro a
    rw [multiplierSeries_coeff, PowerSeries.coeff_X_pow_mul', multiplierCoeff_shift]
    simp only [multiplierSeries_coeff]
  have hunit : (multiplierSeries t p).constantCoeff ≠ 0 := by simpa using hp
  have h := congrArg (PowerSeries.coeff s) (show
      multiplierSeries t (X^r*p) * (multiplierSeries t p)⁻¹ = PowerSeries.X ^ r by
    rw [hshift, mul_assoc, PowerSeries.mul_inv_cancel _ hunit, mul_one])
  simpa only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    multiplierSeries_coeff, PowerSeries.coeff_X_pow, reciprocalCoeff,
    mul_comm (multiplierCoeff t (X^r*p) _)] using h

/-- The actual same-parity terminal moment paired with the local quotient
coefficient. The unordered sum is valid for every pair of orders. -/
theorem terminalMoment_quotientCoeff_hasSum (E : BoundedPaths.Environment)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (hp : p.eval 0 ≠ 0)
    (r s : ℕ) :
    HasSum (fun x => terminalMoment E dual t p r x * quotientCoeff t p (Q E.rates dual x) s)
      (if s = r then 1 else 0) := by
  have h := hasSum_sum (s := Finset.range (s+1)) fun a _ =>
    (terminalMoment_coeff_hasSum E dual t ht p a r).mul_left (reciprocalCoeff t p (s-a))
  rw [reciprocal_cancel_coeff t p hp r s] at h
  convert h using 1
  funext x
  rw [quotientCoeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem rowMoment_eq_terminalMoment (E : BoundedPaths.Environment) (t : ℝ)
    (p : Polynomial ℝ) (z : Point) (k : ℕ) (hk : k ≤ z.1.second) :
    rowMoment E.rates (BoundedSpectralMeasure.measure E) z (rowFactor t p z.1.second k) =
      (terminalMoment E z.1.isDual t p (z.1.second-k) z.2 : ℂ) := by
  rw [rowMoment_eq_entireMoment, terminalMoment_eq_integral]
  simp only [entireMoment, rowFactor, hk, ite_true, multiplier_ofReal, Complex.ofReal_mul,
    ← integral_complex_ofReal, Complex.ofReal_pow]

/-- Lemma 10.2 at any actual level, with the spectral sign and the local
Taylor sign present. This includes the last index, of order zero. -/
theorem signedPsi_dualBasis_hasSum (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (hp : p.eval 0 ≠ 0)
    (L : Level) (k l : Fin L.second) :
    HasSum (fun x =>
      signedPsi E.rates (BoundedSpectralMeasure.measure E) t p (L, x) (L.second-k.val) *
        dualBasis E.rates t p (L, x) l.val) (if k = l then 1 else 0) := by
  have hk : L.second-k.val ≤ (L, (0 : ℕ)).1.second := Nat.sub_le _ _
  have hk' : L.second - (L.second-k.val) = k.val := by have := k.isLt; omega
  have hk'' : L.second-k.val-L.second = 0 := Nat.sub_eq_zero_of_le hk
  have hterm (x : ℕ) :
      signedPsi E.rates (BoundedSpectralMeasure.measure E) t p (L, x) (L.second-k.val) *
        dualBasis E.rates t p (L, x) l.val =
      ((terminalMoment E L.isDual t p k.val x * quotientCoeff t p (Q E.rates L.isDual x) l.val : ℝ) : ℂ) *
        ((-1 : ℂ)^k.val * (-1 : ℂ)^l.val) := by
    rw [signedPsi, dualBasis, rowMoment_eq_terminalMoment E t p (L, x) _ hk]
    simp only [hk', hk'', add_zero]
    rw [← quotientCoeff_eq_source E.rates t p hp (L, x), Complex.ofReal_mul]
    ring
  simp only [hterm]
  have h := ((Complex.hasSum_ofReal).2
    (terminalMoment_quotientCoeff_hasSum E L.isDual t ht p hp k.val l.val)).mul_right
      ((-1 : ℂ)^k.val * (-1 : ℂ)^l.val)
  convert h using 1
  by_cases he : k = l
  · subst l
    simp [← pow_add, ← two_mul, pow_mul]
  · have hre : (l : ℕ) ≠ k := fun hh => he (Fin.ext hh.symm)
    simp [he, hre]

/-- The products in the paper's pairing have a summable absolute value. -/
theorem signedPsi_dualBasis_norm_summable (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (hp : p.eval 0 ≠ 0)
    (L : Level) (k l : Fin L.second) :
    Summable (fun x => ‖
      signedPsi E.rates (BoundedSpectralMeasure.measure E) t p (L, x) (L.second-k.val) *
        dualBasis E.rates t p (L, x) l.val‖) :=
  (signedPsi_dualBasis_hasSum E t ht p hp L k l).summable.norm

/-- The two signed families are biorthogonal, so the local coefficient
functions are linearly independent at every actual level. -/
theorem dualBasis_linearIndependent (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (hp : p.eval 0 ≠ 0) (L : Level) :
    LinearIndependent ℂ (fun a : Fin L.second => fun x : ℕ =>
      dualBasis E.rates t p (L, x) a.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let row (x : ℕ) := signedPsi E.rates (BoundedSpectralMeasure.measure E) t p
    (L, x) (L.second-j.val)
  have hs := hasSum_sum (s := (Finset.univ : Finset (Fin L.second))) fun a _ =>
    (signedPsi_dualBasis_hasSum E t ht p hp L j a).mul_left (c a)
  have hz (x : ℕ) :
      (∑ a : Fin L.second, c a * (row x * dualBasis E.rates t p (L, x) a.val)) = 0 := by
    have hcx := congrFun hc x
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hcx
    simp_rw [mul_left_comm _ (row x)]
    rw [← Finset.mul_sum, hcx, mul_zero]
  change HasSum (fun x => ∑ a : Fin L.second, c a *
    (row x * dualBasis E.rates t p (L, x) a.val)) _ at hs
  simp only [hz, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hs
  exact hs.unique (hasSum_zero (β := ℕ))

/-- The coefficient of degree `a` in the recurrence polynomial for site `x`
and the parity of level `L`. -/
def polynomialCoeff (R : Rates) (L : Level) (a : ℕ) (x : ℕ) : ℂ :=
  ((Q R L.isDual x).coeff a : ℂ)

private theorem polynomialCoeff_eq_quotientCoeff_sum (t : ℝ)
    (p q : Polynomial ℝ) (hp : p.eval 0 ≠ 0) (j : ℕ) :
    q.coeff j = ∑ a ∈ Finset.range (j+1), multiplierCoeff t p (j-a) * quotientCoeff t p q a := by
  let Q' : PowerSeries ℝ := PowerSeries.mk q.coeff
  let P := multiplierSeries t p
  have hunit : P.constantCoeff ≠ 0 := by simpa [P] using hp
  have hquot (a : ℕ) : PowerSeries.coeff a (Q' * P⁻¹) = quotientCoeff t p q a := by
    simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Q', PowerSeries.coeff_mk, P, quotientCoeff, reciprocalCoeff, mul_comm (q.coeff _)]
  have h := congrArg (PowerSeries.coeff j) (show (Q' * P⁻¹) * P = Q' by
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hunit, mul_one])
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [hquot, P, multiplierSeries_coeff, Q', PowerSeries.coeff_mk,
    mul_comm (quotientCoeff t p q _)] using h.symm

private theorem neg_one_pow_mul_self (a : ℕ) : (-1 : ℂ)^a * (-1 : ℂ)^a = 1 := by
  simp [← pow_add, ← two_mul, pow_mul]

/-- The triangular change of basis and its inverse for (94) and (95).
Both spans start at coefficient zero and stop below the physical rank. -/
theorem dualBasis_span_eq_polynomialCoeff_span (R : Rates) (t : ℝ)
    (p : Polynomial ℝ) (hp : p.eval 0 ≠ 0) (L : Level) :
    Submodule.span ℂ (Set.range (fun a : Fin L.second => fun x : ℕ =>
      dualBasis R t p (L, x) a.val)) =
      Submodule.span ℂ (Set.range (fun a : Fin L.second => polynomialCoeff R L a.val)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have h (a : ℕ) (ha : a ∈ Finset.range (j.val+1)) : a < L.second := by
      have := j.isLt
      have := Finset.mem_range.mp ha
      omega
    have hexp : (fun x : ℕ => dualBasis R t p (L, x) j.val) =
        ∑ a ∈ Finset.range (j.val+1),
          (((-1 : ℂ)^j.val) * (reciprocalCoeff t p (j.val-a) : ℂ)) • polynomialCoeff R L a := by
      funext x
      simp only [dualBasis, ← quotientCoeff_eq_source R t p hp (L, x), quotientCoeff,
        Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_assoc, polynomialCoeff]
    change (fun x : ℕ => dualBasis R t p (L, x) j.val) ∈ _
    rw [hexp]
    apply Submodule.sum_mem _
    intro a ha
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, h a ha⟩, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have h (a : ℕ) (ha : a ∈ Finset.range (j.val+1)) : a < L.second := by
      have := j.isLt
      have := Finset.mem_range.mp ha
      omega
    have hexp : polynomialCoeff R L j.val = ∑ a ∈ Finset.range (j.val+1),
        (((-1 : ℂ)^a) * (multiplierCoeff t p (j.val-a) : ℂ)) •
          (fun x : ℕ => dualBasis R t p (L, x) a) := by
      funext x
      simp only [polynomialCoeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [polynomialCoeff_eq_quotientCoeff_sum t p (Q R L.isDual x) hp j.val]
      push_cast
      apply Finset.sum_congr rfl
      intro a _
      rw [dualBasis, ← quotientCoeff_eq_source R t p hp (L, x)]
      calc
        _ = (((-1 : ℂ)^a) * (-1 : ℂ)^a) *
            ((multiplierCoeff t p (j.val-a) : ℂ) *
              (quotientCoeff t p (Q R L.isDual x) a : ℂ)) := by
          rw [neg_one_pow_mul_self, one_mul]
        _ = _ := by ring
    change polynomialCoeff R L j.val ∈ _
    rw [hexp]
    apply Submodule.sum_mem _
    intro a ha
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, h a ha⟩, rfl⟩)

open FiniteTransferPropagation VirtualPolynomialBasis
open scoped Matrix

private theorem transfer_column_coeff {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (B k m : ℕ) :
    (fun _ : Fin B => (1 : ℝ)) ᵥ* product R B (2*k) m =
      fun y => R.birth 0 ^ (m/2) * coefficientRow R (WeightedTransferBounds.parity m) B (m/2) y := by
  induction m with
  | zero =>
    simp only [product_zero, Matrix.vecMul_one, Nat.zero_div, pow_zero, one_mul]
    funext y
    simpa [WeightedTransferBounds.parity, coefficientRow, coeff_zero_eq_eval_zero] using
      (Q_false_eval_zero hR hL y.val).symm
  | succ m ih =>
    have hs : product R B (2*k) (m+1) = product R B (2*k) m * step R B (2*k+m) :=
      matrixProduct_succ_right (step R B) _ _
    rw [hs, ← Matrix.vecMul_vecMul, ih, PropagatedPolynomialBasis.const_vecMul]
    by_cases hm : m % 2 = 0
    · have hstep : (2*k+m+1) % 2 = 1 := by omega
      have hprev : WeightedTransferBounds.parity m = false := by
        simp [WeightedTransferBounds.parity, hm]
      have hnext : WeightedTransferBounds.parity (m+1) = true := by
        simp [WeightedTransferBounds.parity, show (m+1)%2 = 1 by omega]
      rw [step, if_pos hstep, hprev, hnext, coefficientRow_same hR hL,
        show (m+1)/2 = m/2 by omega]
    · have hstep : (2*k+m+1) % 2 ≠ 1 := by omega
      have hprev : WeightedTransferBounds.parity m = true := by
        simp [WeightedTransferBounds.parity, show m%2 = 1 by omega]
      have hnext : WeightedTransferBounds.parity (m+1) = false := by
        simp [WeightedTransferBounds.parity, show (m+1)%2 = 0 by omega]
      rw [step, if_neg hstep, hprev, hnext, coefficientRow_up hR hL,
        show (m+1)/2 = m/2+1 by omega, pow_succ]
      funext y
      ring

/-- The real-site virtual row from insertion at `(k,k+1)` to `L` in the
normalization of §10.1. The virtual row at insertion is one. The support
lies below the destination site, so the sum is finite. -/
def virtualTransfer (R : Rates) (L : Level) (k : Fin L.second) (y : ℕ) : ℂ :=
  ∑ x ∈ Finset.range (y+1), paperTransfer R (.original k.val, x) (L, y)

/-- The paper's virtual row is the recurrence coefficient of the indicated
degree, with the sign from its normalized Up transfers. -/
theorem virtualTransfer_eq_polynomialCoeff {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (L : Level) (k : Fin L.second) (y : ℕ) :
    virtualTransfer R L k y =
      (-1 : ℂ)^(L.second-1-k.val) * polynomialCoeff R L (L.second-1-k.val) y := by
  let m := L.height-2*k.val
  have hdeg : m/2 = L.second-1-k.val := by
    have hk := k.isLt
    have hl := second_eq_height L
    dsimp [m]
    omega
  have hparity : WeightedTransferBounds.parity m = L.isDual := by
    cases L with
    | original n =>
      have hk : k.val < n+1 := k.isLt
      have hm : m % 2 = 0 := by dsimp [m, Level.height]; omega
      simp [WeightedTransferBounds.parity, Level.isDual, hm]
    | dual n =>
      have hk : k.val < n+1 := k.isLt
      have hm : m % 2 = 1 := by dsimp [m, Level.height]; omega
      simp [WeightedTransferBounds.parity, Level.isDual, hm]
  have hcolumn : (∑ x ∈ Finset.range (y+1), natProduct R (2*k.val) m x y) =
      R.birth 0 ^ (m/2) * (Q R L.isDual y).coeff (m/2) := by
    have h := congrFun (transfer_column_coeff hR hL (y+1) k.val m) (⟨y, by omega⟩ : Fin (y+1))
    simp only [Matrix.vecMul, dotProduct, one_mul, coefficientRow, hparity] at h
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [finiteproduct_eq_natProduct] using h
  have hb : (R.birth (0 : ℤ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by simpa using (hR.birth_nat_pos 0).ne')
  change (∑ x ∈ Finset.range (y+1), (-1 : ℂ)^(L.second-(k.val+1)) *
    ((natProduct R (2*k.val) m x y : ℂ) / (R.birth 0 : ℂ)^(L.second-(k.val+1)))) = _
  have hs : L.second-(k.val+1) = m/2 := by omega
  simp only [hs, div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
  rw [hcolumn, Complex.ofReal_mul, Complex.ofReal_pow, mul_right_comm _ _ ((_ : ℂ)⁻¹),
    mul_inv_cancel₀ (pow_ne_zero _ hb), one_mul, hdeg, polynomialCoeff]

/-- The virtual rows of Lemma 10.3 span the first `L.second` polynomial
coefficient functions. Insertion order reverses coefficient order. -/
theorem virtualTransfer_span_eq_polynomialCoeff_span {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (L : Level) :
    Submodule.span ℂ (Set.range (virtualTransfer R L)) =
      Submodule.span ℂ (Set.range (fun a : Fin L.second => polynomialCoeff R L a.val)) := by
  let reverse (a : Fin L.second) : Fin L.second :=
    ⟨L.second-1-a.val, by have := a.isLt; omega⟩
  have hrow (a : Fin L.second) : virtualTransfer R L a =
      ((-1 : ℂ)^(reverse a).val) • polynomialCoeff R L (reverse a).val := by
    funext x
    simpa [reverse] using virtualTransfer_eq_polynomialCoeff hR hL L a x
  have hinvol (a : Fin L.second) : reverse (reverse a) = a := by
    apply Fin.ext
    have := a.isLt
    dsimp [reverse]
    omega
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    rw [hrow]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨reverse a, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    have he := hrow (reverse a)
    rw [hinvol] at he
    have hscalar : (-1 : ℂ)^a.val ≠ 0 := pow_ne_zero _ (by norm_num)
    change polynomialCoeff R L a.val ∈ _
    apply (Submodule.smul_mem_iff _ hscalar).mp
    rw [← he]
    exact Submodule.subset_span ⟨reverse a, rfl⟩

/-- The span identity of Lemma 10.3 at either parity, for the coefficient
orders used in (99). -/
theorem dualBasis_span_eq_virtualTransfer_span {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (t : ℝ) (p : Polynomial ℝ) (hp : p.eval 0 ≠ 0)
    (L : Level) :
    Submodule.span ℂ (Set.range (fun a : Fin L.second => fun x : ℕ =>
      dualBasis R t p (L, x) a.val)) = Submodule.span ℂ (Set.range (virtualTransfer R L)) := by
  rw [dualBasis_span_eq_polynomialCoeff_span R t p hp,
    virtualTransfer_span_eq_polynomialCoeff_span hR hL]

/-- The signed local coefficient functions are a basis of the actual
normalized virtual-row span. -/
def virtualTransferBasis (E : BoundedPaths.Environment) (hL : E.rates.lattice = .halfLine)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (hp : p.eval 0 ≠ 0) (L : Level) :
    Module.Basis (Fin L.second) ℂ (Submodule.span ℂ (Set.range (virtualTransfer E.rates L))) :=
  (dualBasis_span_eq_virtualTransfer_span E.positive hL t p hp L) ▸
    Module.Basis.span (dualBasis_linearIndependent E t ht p hp L)

end KM.CoherentFactorBiorthogonality
