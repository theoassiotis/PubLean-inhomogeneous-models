module

public import KM.Remark114Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Algebra.MvPolynomial
public import DetStructures.Gibbs

/-! Every probability mixture of the normalized Karlin–McGregor basis
has uniquely determined coefficients under the source Laurent-positivity
assumption. The determinant inner products recover each coefficient. -/

@[expose] public section

noncomputable section

open MeasureTheory Finset Set
open scoped ENNReal BigOperators

namespace KM.Remark114

open FactorizationExtremality PrefixProbability CoherentSpectralMass HalfLineChambers
open DetStructures.KM.CountableCauchyBinet (Ordered)

theorem exists_spectralCoordinate_eq {Iplus x : ℝ} (hI : 0 < Iplus) (hx : x ∈ Icc 0 Iplus) :
    ∃ z : Circle, spectralCoordinate Iplus z = x := by
  let u := 1 - 2 * x / Iplus
  have hu₀ : -1 ≤ u := by
    dsimp [u]
    have := (div_le_iff₀ hI).2 (show 2 * x ≤ 2 * Iplus by linarith [hx.2])
    linarith
  have hu₁ : u ≤ 1 := by
    dsimp [u]
    linarith [div_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hx.1) hI.le]
  refine ⟨Circle.exp (Real.arccos u), ?_⟩
  rw [spectralCoordinate, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arccos hu₀ hu₁]
  dsimp [u]
  field_simp
  ring

private theorem exists_frequency_tuple {Iplus : ℝ} (hI : 0 < Iplus) {n : ℕ}
    (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ Icc 0 Iplus) :
    ∃ z : Prefix Circle n, (fun i => spectralCoordinate Iplus (z (rankIndex n i))) = x := by
  choose a ha using fun i => exists_spectralCoordinate_eq hI (hx i)
  exact ⟨a ∘ (rankIndex n).symm, funext fun i => by simp [ha]⟩

theorem norm_generatingWeight_le_one (R : Rates) (hL : R.lattice = .halfLine)
    {Iplus : ℝ} (hI : 0 < Iplus) (hP : LaurentPositive R hL Iplus)
    (n : ℕ) (ν : Ordered (n+1)) (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ Icc 0 Iplus) :
    ‖generatingWeight R hL false n ν x‖ ≤ 1 := by
  obtain ⟨z, rfl⟩ := exists_frequency_tuple hI x hx
  simpa only [basisValue, Complex.norm_real] using norm_basisValue_le_one R hL Iplus hP n ν z

theorem continuous_generatingWeight (R : Rates) (hL : R.lattice = .halfLine)
    (n : ℕ) (ν : Ordered (n+1)) : Continuous (generatingWeight R hL false n ν) :=
  (MvPolynomial.continuous_eval _).div_const _

private def normalization (R : Rates) (hL : R.lattice = .halfLine)
    (n : ℕ) (ν : Ordered (n+1)) : ℝ :=
  PackedPolynomial.scalar R (n+1) / harmonic R hL false n (sourceOrdered R hL ν)

private theorem normalization_ne_zero (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (ν : Ordered (n+1)) :
    normalization R hL n ν ≠ 0 := by
  unfold normalization
  exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (hR.birth_nat_pos 0).ne'))
    ((RecursiveHarmonic.positive hR hL n).1 (sourceOrdered R hL ν)).ne'

private theorem vandermonde_mul_basis (R : Rates) (hL : R.lattice = .halfLine)
    (n : ℕ) (ν : Ordered (n+1)) (x : Fin (n+1) → ℝ) :
    PackedPolynomial.vandermonde x * generatingWeight R hL false n ν x =
      normalization R hL n ν * determinantMode R ν x := by
  have h : determinantMode R ν x = PackedPolynomial.vandermonde x *
      MvPolynomial.eval x (MultivariatePolynomial.QExtension R false ν.val) :=
    MultivariatePolynomial.eval_extension_spec (fun i => Q R false (ν.val i)) x
  rw [h]
  simp only [generatingWeight, normalization, MultivariatePolynomial.normalizedQExtension,
    map_mul, MvPolynomial.eval_C, div_eq_mul_inv]
  ring

/-- Evaluate a probability mixture on the spectral cube before torus pullback. -/
def realMixture (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (p : PMF (Ordered (n+1))) (x : Fin (n+1) → ℝ) : ℝ :=
  ∑' ν, (p ν).toReal * generatingWeight R hL false n ν x

theorem torusMixture_eq_realMixture (R : Rates) (hL : R.lattice = .halfLine)
    {Iplus : ℝ} (hP : LaurentPositive R hL Iplus) (n : ℕ) (p : PMF (Ordered (n+1)))
    (z : Prefix Circle n) :
    mixture (positiveBasis R hL Iplus hP) n p z =
      (realMixture R hL n p (fun i => spectralCoordinate Iplus (z (rankIndex n i))) : ℂ) := by
  rw [realMixture, Complex.ofReal_tsum, mixture]
  apply tsum_congr
  intro a
  simp [positiveBasis, basisValue, Complex.real_smul]

private def testWeight (R : Rates) {k : ℕ} (ν : Ordered k) (x : Fin k → ℝ) : ℝ :=
  PackedPolynomial.vandermonde x * determinantMode R ν x

private theorem continuous_testWeight (R : Rates) {k : ℕ} (ν : Ordered k) :
    Continuous (testWeight R ν) := by
  change Continuous (fun x : Fin k → ℝ =>
    (Matrix.vandermonde x).det *
      (Matrix.of fun i j => (Q R false (ν.val i)).eval (x j)).det)
  unfold Matrix.vandermonde
  fun_prop

private theorem ae_cube {w : Measure ℝ} [IsProbabilityMeasure w] {Iplus : ℝ}
    (hw : w.support ⊆ Icc 0 Iplus) (k : ℕ) :
    ∀ᵐ x ∂spectralProduct w k, ∀ i, x i ∈ Icc 0 Iplus := by
  have hSupp : ∀ᵐ x ∂w, x ∈ w.support := Measure.support_mem_ae
  have h : ∀ᵐ x ∂w, x ∈ Icc 0 Iplus := hSupp.mono fun _ hx => hw hx
  exact ae_all_iff.2 fun i =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k => w) (i := i)).eventually h

private theorem test_integral {R : Rates} (hL : R.lattice = .halfLine)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) {Iplus : ℝ} (hI : 0 < Iplus)
    (hS : w.support ⊆ Icc 0 Iplus) (hP : LaurentPositive R hL Iplus)
    (n : ℕ) (p : PMF (Ordered (n+1))) (κ : Ordered (n+1)) :
    ∫ x, realMixture R hL n p x * testWeight R κ x ∂spectralProduct w (n+1) =
      (p κ).toReal * (normalization R hL n κ *
        ((Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ) * ∏ i, (weight R (κ.val i))⁻¹)) := by
  have : IsProbabilityMeasure w := hw.1
  let a (ν : Ordered (n+1)) := (p ν).toReal
  have ha := DetStructures.pmf_toReal_countingProbability p
  let μ := spectralProduct w (n+1)
  have hcompact : IsCompact (Set.univ.pi (fun _ : Fin (n+1) => Set.Icc 0 Iplus)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨M, hbound⟩ := hcompact.exists_bound_of_continuousOn
    (continuous_testWeight R κ).continuousOn
  let F (ν : Ordered (n+1)) (x : Fin (n+1) → ℝ) :=
    a ν * generatingWeight R hL false n ν x * testWeight R κ x
  have hcube := ae_cube hS (n+1)
  have hsum : HasSum (fun ν => ∫ x, F ν x ∂μ)
      (∫ x, realMixture R hL n p x * testWeight R κ x ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (fun ν _ => a ν * M)
      (fun ν => ((continuous_const.mul (continuous_generatingWeight R hL n ν)).mul
        (continuous_testWeight R κ)).aestronglyMeasurable)
      (fun ν => hcube.mono fun x hx => ?_) (ae_of_all _ fun _ => ha.2.1.mul_right M)
      (integrable_const _) (hcube.mono fun x hx => ?_)
    · have hF := norm_generatingWeight_le_one R hL hI hP n ν x hx
      have ht := hbound x (mem_univ_pi.mpr hx)
      simp only [F, norm_mul]
      rw [Real.norm_of_nonneg (show 0 ≤ a ν from ha.1 ν)]
      calc
        a ν * ‖generatingWeight R hL false n ν x‖ * ‖testWeight R κ x‖ ≤
            a ν * 1 * ‖testWeight R κ x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF (ha.1 ν)) (norm_nonneg _)
        _ ≤ a ν * M := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (ha.1 ν)
    · have hd : Summable (fun ν => a ν * generatingWeight R hL false n ν x) :=
        Summable.of_norm_bounded ha.2.1 fun ν => by
          rw [norm_mul, Real.norm_of_nonneg (ha.1 ν)]
          exact mul_le_of_le_one_right (ha.1 ν)
            (norm_generatingWeight_le_one R hL hI hP n ν x hx)
      exact hd.hasSum.mul_right (testWeight R κ x)
  have htest (ν : Ordered (n+1)) :
      (∫ x, F ν x ∂μ) = a ν * (normalization R hL n ν *
        if ν = κ then (Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ) *
            ∏ i, (weight R (ν.val i))⁻¹ else 0) := by
    have he : F ν = fun x => a ν * (normalization R hL n ν *
        (determinantMode R ν x * determinantMode R κ x)) := by
      funext x
      unfold F testWeight
      calc
        _ = a ν * ((PackedPolynomial.vandermonde x * generatingWeight R hL false n ν x) *
            determinantMode R κ x) := by ring
        _ = _ := by rw [vandermonde_mul_basis]; ring
    rw [he, integral_const_mul, integral_const_mul]
    exact congrArg (fun y => a ν * (normalization R hL n ν * y)) (integral_det_mul_det hw ν κ)
  rw [← hsum.tsum_eq]
  simp_rw [htest]
  rw [tsum_eq_single κ]
  · simp [a]
  · intro ν hne
    simp [hne]

/-- Injectivity of the actual probability-mixture transform under the
spectral cube and normalized Laurent coefficient assumptions. -/
theorem mixture_injective (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) {Iplus : ℝ} (hI : 0 < Iplus)
    (hS : w.support ⊆ Icc 0 Iplus) (hP : LaurentPositive R hL Iplus) (n : ℕ) :
    Function.Injective (mixture (positiveBasis R hL Iplus hP) n) := by
  intro p q he
  have : IsProbabilityMeasure w := hw.1
  ext κ
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  have ha : realMixture R hL n p =ᵐ[spectralProduct w (n+1)] realMixture R hL n q :=
    (ae_cube hS (n+1)).mono fun x hx => by
      obtain ⟨z, rfl⟩ := exists_frequency_tuple hI x hx
      have hh := congrFun he z
      rw [torusMixture_eq_realMixture, torusMixture_eq_realMixture] at hh
      exact Complex.ofReal_injective hh
  have hi : (∫ x, realMixture R hL n p x * testWeight R κ x ∂spectralProduct w (n+1)) =
      ∫ x, realMixture R hL n q x * testWeight R κ x ∂spectralProduct w (n+1) :=
    integral_congr_ae (ha.mul (ae_eq_refl _))
  rw [test_integral hL hw hI hS hP, test_integral hL hw hI hS hP] at hi
  refine mul_right_cancel₀ (mul_ne_zero (normalization_ne_zero R hR hL n κ) ?_) hi
  have hpos : 0 < (Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ) := by exact_mod_cast Fintype.card_pos
  exact (mul_pos hpos (Finset.prod_pos fun i _ => inv_pos.mpr (hR.weight_nat_pos _))).ne'

end KM.Remark114
