module

public import KM.FactorizationExtremality
public import KM.CoherentGeneratingFunction
public import KM.HarmonicPolynomialIdentification

/-! The actual normalized original-row Karlin–McGregor basis used in
Remark 11.4, with its conditional nonnegative Laurent expansion. -/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped BigOperators

namespace KM.Remark114

open FactorizationExtremality PrefixProbability TorusCharacteristic
open CoherentSpectralMass HalfLineChambers
open DetStructures.KM.CountableCauchyBinet (Ordered)

/-- The paper's change of variables from the torus to the spectral interval. -/
def spectralCoordinate (Iplus : ℝ) (z : Circle) : ℝ :=
  Iplus / 2 * (1 - (z : ℂ).re)

theorem spectralCoordinate_literal (Iplus : ℝ) (z : Circle) :
    (spectralCoordinate Iplus z : ℂ) =
      (Iplus : ℂ) / 2 * (1 - ((z : ℂ) + ((z⁻¹ : Circle) : ℂ)) / 2) := by
  rw [Circle.coe_inv_eq_conj]
  simp only [spectralCoordinate, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
  have h : (z : ℂ) + (starRingEnd ℂ) (z : ℂ) = 2 * ((z : ℂ).re : ℂ) := by
    apply Complex.ext <;> simp
    ring
  rw [h]
  ring

@[simp] theorem spectralCoordinate_one (Iplus : ℝ) : spectralCoordinate Iplus 1 = 0 := by
  simp [spectralCoordinate]

theorem spectralCoordinate_mem {Iplus : ℝ} (hI : 0 ≤ Iplus) (z : Circle) :
    spectralCoordinate Iplus z ∈ Icc 0 Iplus := by
  have habs : |(z : ℂ).re| ≤ 1 := by
    simpa using Complex.abs_re_le_norm (z : ℂ)
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  unfold spectralCoordinate
  exact ⟨mul_nonneg (by positivity) (by linarith),
    calc Iplus / 2 * (1 - (z : ℂ).re) ≤ Iplus / 2 * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Iplus := by ring⟩

/-- Rank n + 1 in the paper, with the same order as Fin (n + 1). -/
def rankIndex (n : ℕ) : Fin (n+1) ≃ Finset.Iic n where
  toFun i := ⟨i.val, mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩
  invFun i := ⟨i.val, Nat.lt_succ_of_le (mem_Iic.mp i.prop)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The torus pullback of the normalized original-row basis in Remark 11.4. -/
def basisValue (R : Rates) (hL : R.lattice = .halfLine) (Iplus : ℝ) (n : ℕ)
    (ν : Ordered (n+1)) (z : Prefix Circle n) : ℂ :=
  (generatingWeight R hL false n ν (fun i => spectralCoordinate Iplus (z (rankIndex n i))) : ℝ)

theorem basisValue_symmetric (R : Rates) (hL : R.lattice = .halfLine) (Iplus : ℝ)
    (n : ℕ) (ν : Ordered (n+1)) (σ : Equiv.Perm (Finset.Iic n)) (z : Prefix Circle n) :
    basisValue R hL Iplus n ν (fun i => z (σ i)) = basisValue R hL Iplus n ν z := by
  let τ := (rankIndex n).trans (σ.trans (rankIndex n).symm)
  let x (i : Fin (n+1)) := spectralCoordinate Iplus (z (rankIndex n i))
  let p := MultivariatePolynomial.normalizedQExtension R false ν.val
  have hp : MvPolynomial.IsSymmetric p :=
    (MvPolynomial.IsSymmetric.C _).mul (MultivariatePolynomial.QExtension_isSymmetric R false ν.val)
  have h := congrArg (fun q => MvPolynomial.eval x q) (hp τ)
  rw [MvPolynomial.eval_rename] at h
  have hτ (i : Fin (n+1)) : x (τ i) = spectralCoordinate Iplus (z (σ (rankIndex n i))) := by
    simp [x, τ]
  have hτ' : x ∘ τ = fun i => spectralCoordinate Iplus (z (σ (rankIndex n i))) :=
    funext hτ
  rw [hτ'] at h
  unfold basisValue generatingWeight
  exact congrArg (fun y : ℝ => ((y / harmonic R hL false n (sourceOrdered R hL ν) : ℝ) : ℂ))
    h

theorem basisValue_one (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (Iplus : ℝ) (n : ℕ) (ν : Ordered (n+1)) :
    basisValue R hL Iplus n ν (fun _ => 1) = 1 := by
  unfold basisValue generatingWeight
  simp only [spectralCoordinate_one, harmonic, Bool.false_eq_true, ite_false]
  have h := HarmonicPolynomialIdentification.original_eq_eval_normalizedQExtension hR hL n
    (sourceOrdered R hL ν)
  have hv : (fun i : Fin (n+1) => ((sourceOrdered R hL ν).val i).val.toNat) = ν.val := by
    exact congrArg Subtype.val (toNatOrdered_sourceOrdered R hL ν)
  rw [hv] at h
  rw [← h, div_self ((RecursiveHarmonic.positive hR hL n).1 (sourceOrdered R hL ν)).ne']
  simp

/-- The positivity hypothesis in Remark 11.4, in terms of the actual
finite Laurent coefficient probabilities of every normalized basis term. -/
def LaurentPositive (R : Rates) (hL : R.lattice = .halfLine) (Iplus : ℝ) : Prop :=
  ∀ n (ν : Ordered (n+1)), ∃ p : PMF (Prefix ℤ n),
    p.support.Finite ∧ basisValue R hL Iplus n ν = transform p.toMeasure

def positiveBasis (R : Rates) (hL : R.lattice = .halfLine) (Iplus : ℝ)
    (h : LaurentPositive R hL Iplus) : PositiveTorusBasis (fun n => Ordered (n+1)) where
  value := basisValue R hL Iplus
  coefficients := fun n ν => (h n ν).choose
  expansion := fun n ν => (h n ν).choose_spec.2
  symmetric := basisValue_symmetric R hL Iplus

theorem norm_basisValue_le_one (R : Rates) (hL : R.lattice = .halfLine) (Iplus : ℝ)
    (h : LaurentPositive R hL Iplus) (n : ℕ) (ν : Ordered (n+1)) (z : Prefix Circle n) :
    ‖basisValue R hL Iplus n ν z‖ ≤ 1 := by
  obtain ⟨p, _, hp⟩ := h n ν
  rw [hp]
  exact norm_transform_le_one _ _

/-- The function in (83), evaluated on the torus variables of §11.3. -/
def productFamily (Iplus : ℝ) (ψ : ℝ → ℝ) : Family :=
  fun _ z => ∏ i, (ψ (spectralCoordinate Iplus (z i)) : ℂ)

/-- Once the actual generating function is identified with its product,
Proposition 11.2 applies in the normalized Karlin–McGregor mixture class. -/
theorem productFamily_extreme (R : Rates) (hL : R.lattice = .halfLine) (Iplus : ℝ)
    (h : LaurentPositive R hL Iplus) (ψ : ℝ → ℝ)
    (hcoh : productFamily Iplus ψ ∈ coherentFamily (positiveBasis R hL Iplus h)) :
    productFamily Iplus ψ ∈ (coherentFamily (positiveBasis R hL Iplus h)).extremePoints ℝ := by
  obtain ⟨p, hp⟩ := hcoh.1 0
  apply proposition112 _ hcoh p
  intro n z
  unfold productFamily
  apply Finset.prod_congr rfl
  intro i _
  have hvalue := congrFun hp (fun _ => z i)
  have hc : Fintype.card (Finset.Iic (0 : ℕ)) = 1 := by
    rw [← Fintype.card_congr (rankIndex 0)]
    simp
  simpa only [productFamily, Finset.prod_const, Finset.card_univ, hc, pow_one] using hvalue

end KM.Remark114
