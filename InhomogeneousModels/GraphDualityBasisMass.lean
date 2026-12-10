module

public import InhomogeneousModels.GraphDualityBasis
public import DetStructures.Statements
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! The finite, nonnegative monomial expansion in (120). Evaluating the
checked finite alternant recursion at `w = 1 - z` replaces each interval
factor by `(1-r) + r*z`, where `r = aₖ⁻¹`. For `aₖ ≥ 1`, the same recursion
therefore takes place over the nonnegative real coefficient semiring. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators NNReal ENNReal

namespace InhomogeneousModels
namespace GraphDuality

open LevelAlternantBranching (segmentProduct)

def shiftedBranchingWeight {A : Type*} [CommSemiring A] (r c : ℕ → A) :
    (n : ℕ) → W n → (Fin n → A) → A
  | 0, _, _ => 1
  | n + 1, y, z =>
    let segment (lo hi : ℕ) := ∏ k ∈ Finset.Ico lo hi, (c k + r k * z (Fin.last n))
    ∑ x ∈ interlacingRows y,
      (segment 0 (y.val 0) * ∏ i : Fin n, r (x.val i) * segment (x.val i + 1) (y.val i.succ)) *
        shiftedBranchingWeight r c n x (z ∘ Fin.castSucc)

private theorem map_shiftedBranchingWeight {A B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) (r c : ℕ → A) {n : ℕ} (y : W n) (z : Fin n → A) :
    f (shiftedBranchingWeight r c n y z) =
      shiftedBranchingWeight (f ∘ r) (f ∘ c) n y (f ∘ z) := by
  induction n with
  | zero => simp [shiftedBranchingWeight]
  | succ n ih => simp [shiftedBranchingWeight, map_sum, map_prod, ih, Function.comp_def]

private theorem shiftedBranchingWeight_eq {A : Type*} [CommRing A] (r : ℕ → A)
    {n : ℕ} (y : W n) (z : Fin n → A) :
    shiftedBranchingWeight r (fun k => 1 - r k) n y z =
      branchingLevelWeight r n y (fun i => z i - 1) := by
  have he (b t : A) : 1 + b * (t - 1) = (1 - b) + b * t := by ring
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [shiftedBranchingWeight, branchingLevelWeight, levelBranch, segmentProduct, he, ih,
      Function.comp_def]

def shiftedPolynomialOver {A : Type*} [CommSemiring A]
    (r c : ℕ → A) (d : A) {n : ℕ} (x : W n) : MvPolynomial (Fin n) A :=
  MvPolynomial.C d * shiftedBranchingWeight (MvPolynomial.C ∘ r) (MvPolynomial.C ∘ c) n x MvPolynomial.X

private theorem eval₂_shiftedPolynomialOver {A B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) (r c : ℕ → A) (d : A) {n : ℕ} (x : W n) (z : Fin n → B) :
    (shiftedPolynomialOver r c d x).eval₂ f z =
      f d * shiftedBranchingWeight (f ∘ r) (f ∘ c) n x z := by
  change MvPolynomial.eval₂Hom f z (shiftedPolynomialOver r c d x) = _
  rw [shiftedPolynomialOver, map_mul, MvPolynomial.eval₂Hom_C, map_shiftedBranchingWeight]
  simp only [Function.comp_def, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']

/-- The real-coefficient polynomial whose value at `z` is `F_x(1-z;a)`. -/
def shiftedPolynomial (a : Rates) {n : ℕ} (x : W n) : MvPolynomial (Fin n) ℝ :=
  shiftedPolynomialOver (fun k => (a.atSite k)⁻¹) (fun k => 1 - (a.atSite k)⁻¹) (rowH a n x)⁻¹ x

/-- The polynomial identity (120) before extraction of the coefficients. -/
theorem shiftedPolynomial_eval₂ (a : Rates) {n : ℕ} (x : W n) (z : Fin n → ℂ) :
    (shiftedPolynomial a x).eval₂ Complex.ofRealHom z = basis a x (fun i => 1 - z i) := by
  rw [shiftedPolynomial, eval₂_shiftedPolynomialOver]
  simp only [Function.comp_def, Complex.ofRealHom_eq_coe, Complex.ofReal_inv, Complex.ofReal_sub,
    Complex.ofReal_one]
  rw [shiftedBranchingWeight_eq, basis, levelAlternant_eq_branching_complex, div_eq_mul_inv, mul_comm]
  simp only [neg_sub]

private def nonnegativeShiftedPolynomial (a : Rates) {n : ℕ} (x : W n) : MvPolynomial (Fin n) ℝ≥0 :=
  shiftedPolynomialOver (fun k => Real.toNNReal ((a.atSite k)⁻¹))
    (fun k => Real.toNNReal (1 - (a.atSite k)⁻¹)) (Real.toNNReal ((rowH a n x)⁻¹)) x

private theorem map_nonnegativeShiftedPolynomial (a : Rates) (ha : 1 ≤ a.lower) {n : ℕ} (x : W n) :
    MvPolynomial.map NNReal.toRealHom (nonnegativeShiftedPolynomial a x) = shiftedPolynomial a x := by
  have h₁ (k : ℕ) : 0 ≤ (a.atSite k)⁻¹ := inv_nonneg.mpr (a.atSite_pos k).le
  have h₂ (k : ℕ) : 0 ≤ 1 - (a.atSite k)⁻¹ := sub_nonneg.mpr
    ((inv_le_one₀ (a.atSite_pos k)).mpr (ha.trans (a.lower_le k)))
  have h₃ : 0 ≤ (rowH a n x)⁻¹ := inv_nonneg.mpr (rowH_pos a x).le
  rw [MvPolynomial.map_eq_eval₂Hom_C_comp]
  change MvPolynomial.eval₂ (MvPolynomial.C.comp NNReal.toRealHom) MvPolynomial.X
    (nonnegativeShiftedPolynomial a x) = _
  rw [nonnegativeShiftedPolynomial, eval₂_shiftedPolynomialOver, shiftedPolynomial, shiftedPolynomialOver]
  simp only [Function.comp_def, RingHom.comp_apply, NNReal.coe_toRealHom, Real.coe_toNNReal _ (h₁ _),
    Real.coe_toNNReal _ (h₂ _), Real.coe_toNNReal _ h₃]

/-- Coefficient of the actual source monomial `∏ᵢ zᵢ^(qᵢ)`. -/
def basisMass (a : Rates) {n : ℕ} (x : W n) (q : Fin n → ℕ) : ℝ :=
  (shiftedPolynomial a x).coeff (Finsupp.equivFunOnFinite.symm q)

/-- Exact finite support of the polynomial coefficients. -/
def basisSupport (a : Rates) {n : ℕ} (x : W n) : Finset (Fin n → ℕ) :=
  (shiftedPolynomial a x).support.map Finsupp.equivFunOnFinite.toEmbedding

theorem mem_basisSupport_iff (a : Rates) {n : ℕ} (x : W n) (q : Fin n → ℕ) :
    q ∈ basisSupport a x ↔ basisMass a x q ≠ 0 := by
  let e : (Fin n →₀ ℕ) ≃ (Fin n → ℕ) := Finsupp.equivFunOnFinite
  rw [← e.apply_symm_apply q]
  simp [basisSupport, basisMass, e, MvPolynomial.mem_support_iff]

theorem basisMass_nonneg (a : Rates) (ha : 1 ≤ a.lower) {n : ℕ} (x : W n) (q : Fin n → ℕ) :
    0 ≤ basisMass a x q := by
  rw [basisMass, ← map_nonnegativeShiftedPolynomial a ha x, MvPolynomial.coeff_map]
  exact NNReal.zero_le_coe

/-- Equation (120) with the finite support made explicit. -/
theorem basis_one_sub_sum (a : Rates) {n : ℕ} (x : W n) (z : Fin n → ℂ) :
    basis a x (fun i => 1 - z i) =
      ∑ q ∈ basisSupport a x, (basisMass a x q : ℂ) * ∏ i, z i ^ q i := by
  rw [← shiftedPolynomial_eval₂, MvPolynomial.eval₂_eq', basisSupport, Finset.sum_map]
  simp only [basisMass, Equiv.toEmbedding_apply, Equiv.symm_apply_apply, Complex.ofRealHom_eq_coe]
  rfl

/-- Equation (120) as an absolutely convergent expansion over all
nonnegative integer exponent vectors, including outside the unit polydisk. -/
theorem basis_one_sub_hasSum (a : Rates) {n : ℕ} (x : W n) (z : Fin n → ℂ) :
    HasSum (fun q : Fin n → ℕ => (basisMass a x q : ℂ) * ∏ i, z i ^ q i)
      (basis a x (fun i => 1 - z i)) := by
  rw [basis_one_sub_sum]
  apply hasSum_sum_of_ne_finset_zero
  intro q hq
  have he := not_ne_iff.mp ((mem_basisSupport_iff a x q).not.mp hq)
  simp [he]

theorem basisMass_hasSum_one (a : Rates) {n : ℕ} (x : W n) : HasSum (basisMass a x) 1 := by
  have h := basis_one_sub_hasSum a x (fun _ => 1)
  have hz : (fun _ : Fin n => (1 : ℂ) - 1) = 0 := funext (fun _ => sub_self 1)
  simp only [one_pow, Finset.prod_const_one, mul_one, hz, basis_zero] at h
  exact Complex.hasSum_ofReal.mp h

theorem basisMass_sum_one (a : Rates) {n : ℕ} (x : W n) :
    ∑ q ∈ basisSupport a x, basisMass a x q = 1 := by
  have h := (basisMass_hasSum_one a x).tsum_eq
  rw [tsum_eq_sum (s := basisSupport a x)] at h
  · exact h
  · intro q hq
    exact not_ne_iff.mp ((mem_basisSupport_iff a x q).not.mp hq)

/-- The characteristic polynomial has norm at most one on the closed unit
polydisk. -/
theorem basis_one_sub_norm_le_one (a : Rates) (ha : 1 ≤ a.lower) {n : ℕ} (x : W n)
    (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) : ‖basis a x (fun i => 1 - z i)‖ ≤ 1 := by
  rw [basis_one_sub_sum]
  calc
    _ ≤ ∑ q ∈ basisSupport a x, ‖(basisMass a x q : ℂ) * ∏ i, z i ^ q i‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ basisSupport a x, basisMass a x q := by
      apply Finset.sum_le_sum
      intro q _
      have hq := basisMass_nonneg a ha x q
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq, Complex.norm_prod]
      simp only [norm_pow]
      exact mul_le_of_le_one_right hq (Finset.prod_le_one₀ (fun _ _ => by positivity)
        (fun i _ => pow_le_one₀ (norm_nonneg _) (hz i)))
    _ = 1 := basisMass_sum_one a x

/-- The coefficients in (120) give a genuine probability distribution. -/
theorem basisMass_probability (a : Rates) (ha : 1 ≤ a.lower) {n : ℕ} (x : W n) :
    DetStructures.CountingProbability (basisMass a x) :=
  ⟨basisMass_nonneg a ha x, (basisMass_hasSum_one a x).summable, (basisMass_hasSum_one a x).tsum_eq⟩

/-- The coefficient distribution as a `PMF` on `Fin n → ℕ`. -/
def basisPMF (a : Rates) (ha : 1 ≤ a.lower) {n : ℕ} (x : W n) : PMF (Fin n → ℕ) :=
  ⟨fun q => ENNReal.ofReal (basisMass a x q), ENNReal.summable.hasSum_iff.mpr (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (basisMass_nonneg a ha x) (basisMass_hasSum_one a x).summable,
      (basisMass_hasSum_one a x).tsum_eq, ENNReal.ofReal_one])⟩

@[simp] theorem basisPMF_apply (a : Rates) (ha : 1 ≤ a.lower) {n : ℕ} (x : W n) (q : Fin n → ℕ) :
    basisPMF a ha x q = ENNReal.ofReal (basisMass a x q) := rfl

end GraphDuality
end InhomogeneousModels
