module

public import KM.TaylorKernelRemainder
public import KM.PropagatedPolynomialBasis
public import KM.TransferStabilization
public import KM.WeightedTransferBounds

                                                                            
                                                                           
                                                                   

                                                                    
                                                                         
                                                                        
                                                                          
                                                                        
                                                                            
                                                                       
                                                                          
@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter Complex
open scoped BigOperators Topology Matrix
namespace KM.PolynomialTransferDictionary
open BoundedPaths WeightedTransferBounds FiniteTransferPropagation VirtualPolynomialBasis

/-- Actual polynomial Taylor quotient after dropping the first k coefficients. -/
def drop (p : Polynomial ℝ) : ℕ → Polynomial ℝ
  | 0 => p
  | k+1 => (drop p k).divX

@[simp] theorem drop_zero (p : Polynomial ℝ) : drop p 0 = p := rfl
@[simp] theorem drop_succ (p : Polynomial ℝ) (k : ℕ) : drop p (k+1) = (drop p k).divX := rfl

theorem coeff_drop (p : Polynomial ℝ) (k j : ℕ) : (drop p k).coeff j = p.coeff (j+k) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [drop_succ, coeff_divX, ih]
    congr 1
    omega

/-- The single polynomial quotient equals the actual removable divided
difference at every complex point, including zero. -/
theorem eval_divX_eq_dslope (p : Polynomial ℝ) (z : ℂ) :
    p.divX.eval₂ (algebraMap ℝ ℂ) z = dslope (fun u => p.eval₂ (algebraMap ℝ ℂ) u) 0 z := by
  by_cases hz : z = 0
  · subst z
    rw [dslope_same]
    have hd := Polynomial.deriv (p.map (algebraMap ℝ ℂ)) (x := (0 : ℂ))
    simp only [← eval₂_eq_eval_map] at hd
    rw [hd]
    simp only [eval₂_at_zero, ← coeff_zero_eq_eval_zero, coeff_derivative, coeff_map,
      coeff_divX, zero_add, Nat.cast_zero, zero_add, mul_one]
  · apply mul_left_cancel₀ hz
    have hs := sub_smul_dslope (fun u => p.eval₂ (algebraMap ℝ ℂ) u) (0 : ℂ) z
    simp only [sub_zero, smul_eq_mul] at hs
    have hp := congrArg (fun q : Polynomial ℝ => q.eval₂ (algebraMap ℝ ℂ) z) (divX_mul_X_add p)
    simp only [eval₂_add, eval₂_mul, eval₂_X, eval₂_C] at hp
    rw [hs]
    have he : p.eval₂ (algebraMap ℝ ℂ) 0 = (p.coeff 0 : ℂ) := by simp
    rw [he]
    linear_combination hp

theorem eval_drop_eq_remainder (p : Polynomial ℝ) (k : ℕ) (z : ℂ) :
    (drop p k).eval₂ (algebraMap ℝ ℂ) z =
      TaylorKernelRemainder.remainder (fun u => p.eval₂ (algebraMap ℝ ℂ) u) k z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [drop_succ, eval_divX_eq_dslope]
    have he : (fun u => (drop p k).eval₂ (algebraMap ℝ ℂ) u) =
        TaylorKernelRemainder.remainder (fun u => p.eval₂ (algebraMap ℝ ℂ) u) k := funext ih
    rw [he]
    rfl

/-- Exact number of signed Up steps in a physical level interval. -/
def numberUp (l m : ℕ) : ℕ := (l+m)/2-l/2

/-- Actual coefficient-row propagation, with every birth-rate power and
coefficient shift retained. -/
theorem coefficientRow_product {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (B l m j : ℕ) :
    coefficientRow R (parity l) B j ᵥ* product R B l m =
      fun y => R.birth 0 ^ numberUp l m * coefficientRow R (parity (l+m)) B (j+numberUp l m) y := by
  induction m with
  | zero => simp [product, matrixProduct, numberUp]
  | succ m ih =>
    have hp : product R B l (m+1) = product R B l m * step R B (l+m) :=
      matrixProduct_succ_right _ l m
    rw [hp, ← Matrix.vecMul_vecMul, ih, PropagatedPolynomialBasis.const_vecMul]
    by_cases hm : (l+m+1)%2 = 1
    · have h0 : (l+m)%2 = 0 := by omega
      have ha : numberUp l (m+1) = numberUp l m := by unfold numberUp; omega
      simp only [step, hm, ite_true, parity, h0, Nat.zero_ne_one, decide_false]
      rw [coefficientRow_same hR hL]
      simp only [ha, show l+(m+1) = l+m+1 by omega, hm, decide_true]
    · have h1 : (l+m)%2 = 1 := by omega
      have h0 : (l+m+1)%2 = 0 := by omega
      have ha : numberUp l (m+1) = numberUp l m + 1 := by unfold numberUp; omega
      simp only [step, hm, ite_false, parity, h1, decide_true]
      rw [coefficientRow_up hR hL]
      funext y
      simp only [ha, show l+(m+1) = l+m+1 by omega, h0, Nat.zero_ne_one, decide_false,
        pow_succ]
      rw [show j + numberUp l m + 1 = j + (numberUp l m + 1) by omega]
      ring

/-- The actual finite transfer column is the genuine finite Q-basis
expansion of the polynomial Taylor quotient. -/
theorem product_column_polynomial {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (B l m : ℕ) (y : Fin B) :
    (∑ x : Fin B, C (product R B l m x y) * Q R (parity l) x.val) =
      C (R.birth 0 ^ numberUp l m) * drop (Q R (parity (l+m)) y.val) (numberUp l m) := by
  ext j
  have h := congrFun (coefficientRow_product hR hL B l m j) y
  simp only [Matrix.vecMul, dotProduct, coefficientRow] at h
  simp only [finsetSum_coeff, coeff_C_mul, coeff_drop]
  simpa only [mul_comm] using h

/-- The actual weighted row-measure polynomial pairing. -/
def spectralPairing (E : Environment) (dual : Bool) (x : ℕ) : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun p := weight (activeRates E.rates dual) x * ∫ u, (Q E.rates dual x).eval u * p.eval u
    ∂BoundedSpectralMeasure.activeMeasure E dual
  map_add' p q := by
    simp only [eval_add, mul_add]
    rw [integral_add
      (SpectralCoefficients.integrable_continuous_active E dual (by fun_prop))
      (SpectralCoefficients.integrable_continuous_active E dual (by fun_prop)), mul_add]
  map_smul' a p := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply]
    have he : (fun u => (Q E.rates dual x).eval u * (a * p.eval u)) =
        fun u => a * ((Q E.rates dual x).eval u * p.eval u) := by ext u; ring
    rw [he, integral_const_mul]
    ring

theorem spectralPairing_C_mul (E : Environment) (dual : Bool) (x : ℕ) (a : ℝ) (p : Polynomial ℝ) :
    spectralPairing E dual x (C a * p) = a * spectralPairing E dual x p := by
  rw [← smul_eq_C_mul, map_smul]
  rfl

/-- Genuine orthogonality of the constructed measure extracts the actual Q
basis coefficient with the source row weight. -/
theorem spectralPairing_Q (E : Environment) (dual : Bool) (x y : ℕ) :
    spectralPairing E dual x (Q E.rates dual y) = if x = y then 1 else 0 := by
  have h := (BoundedSpectralMeasure.active_specification E dual).2.2 x y |>.2
  simp only [SpectralTransition.Q_active_false] at h
  change weight (activeRates E.rates dual) x * _ = _
  rw [h]
  by_cases he : x = y
  · subst y
    simp only [ite_true, mul_inv_cancel₀ (ne_of_gt (SpectralTransition.active_weight_pos E dual x))]
  · simp [he]

/-- Exact finite transfer entry as a weighted spectral polynomial quotient. -/
theorem product_eq_spectralPairing (E : Environment) (B l m : ℕ) (x y : Fin B) :
    product E.rates B l m x y = E.rates.birth 0 ^ numberUp l m *
      spectralPairing E (parity l) x.val (drop (Q E.rates (parity (l+m)) y.val) (numberUp l m)) := by
  have h := congrArg (spectralPairing E (parity l) x.val)
    (product_column_polynomial E.positive E.halfLine B l m y)
  simp only [map_sum, spectralPairing_C_mul, spectralPairing_Q] at h
  have he : (∑ z : Fin B, product E.rates B l m z y * (if x.val = z.val then (1 : ℝ) else 0)) =
      product E.rates B l m x y := by
    have heq (z : Fin B) : x.val = z.val ↔ z = x := by constructor <;> intro hz; exact (Fin.ext hz).symm; subst z; rfl
    simp only [heq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [he] at h
  exact h

/-- Exact actual transfer polynomial dictionary, without any spatial cutoff
or analytic expansion premise. -/
theorem natProduct_eq_spectralPairing (E : Environment) (l m x y : ℕ) :
    natProduct E.rates l m x y = E.rates.birth 0 ^ numberUp l m *
      spectralPairing E (parity l) x (drop (Q E.rates (parity (l+m)) y) (numberUp l m)) := by
  let B := max x y + 1
  have hx : x < B := by dsimp [B]; omega
  have hy : y < B := by dsimp [B]; omega
  rw [natProduct_eq_finiteproduct E.rates B l m x y hx hy]
  exact product_eq_spectralPairing E B l m ⟨x,hx⟩ ⟨y,hy⟩

/-- Real-line evaluation of a genuine real polynomial commutes with the
coefficient embedding into the complex plane. -/
private theorem eval_drop_real (p : Polynomial ℝ) (a : ℕ) (u : ℝ) :
    (((drop p a).eval u : ℝ) : ℂ) = (drop p a).eval₂ (algebraMap ℝ ℂ) (u : ℂ) :=
  ((drop p a).eval₂_at_apply (algebraMap ℝ ℂ) u).symm

/-- Actual all-parity spectral dictionary in the derivative-defined complex
remainder convention used by the literal contour kernel. -/
theorem natProduct_eq_remainder_integral (E : Environment) (l k x y : ℕ) (hlk : l ≤ k) :
    (natProduct E.rates l (k-l) x y : ℂ) =
      (E.rates.birth 0 : ℂ)^(k/2-l/2) *
        (((weight (activeRates E.rates (parity l)) x : ℝ) : ℂ) *
          ∫ u, polyValue E.rates (parity l) x (u : ℂ) *
            TaylorKernelRemainder.remainder (fun z => polyValue E.rates (parity k) y z)
              (k/2-l/2) (u : ℂ) ∂BoundedSpectralMeasure.activeMeasure E (parity l)) := by
  rw [natProduct_eq_spectralPairing]
  have he : l+(k-l) = k := by omega
  simp only [numberUp, he, Complex.ofReal_mul, Complex.ofReal_pow]
  congr 1
  change ((weight (activeRates E.rates (parity l)) x *
    ∫ u, (Q E.rates (parity l) x).eval u * (drop (Q E.rates (parity k) y) (k/2-l/2)).eval u
      ∂BoundedSpectralMeasure.activeMeasure E (parity l) : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul, ← integral_complex_ofReal]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    dsimp only
    rw [Complex.ofReal_mul, eval_drop_real, eval_drop_eq_remainder]
    have hq : (((Q E.rates (parity l) x).eval u : ℝ) : ℂ) = polyValue E.rates (parity l) x (u : ℂ) :=
      ((Q E.rates (parity l) x).eval₂_at_apply (algebraMap ℝ ℂ) u).symm
    rw [hq]
    rfl

end KM.PolynomialTransferDictionary
