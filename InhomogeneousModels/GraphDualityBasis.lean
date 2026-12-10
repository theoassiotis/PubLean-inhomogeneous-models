module

public import InhomogeneousModels.LevelAlternantIdentity
public import Mathlib.Algebra.MvPolynomial.Monad

/-! The normalized polynomial basis and its adjacent-row identity from
(117)–(118) of arXiv:2310.18055v2. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace InhomogeneousModels
namespace GraphDuality

open LevelAlternantBranching (segmentProduct)

/-- The symmetric polynomial in (117), evaluated at `w`. -/
def basis (a : Rates) {n : ℕ} (x : W n) (w : Fin n → ℂ) : ℂ :=
  levelAlternant a x (fun i => -w i) / (rowH a n x : ℂ)

/-- The polynomial in the source variables before evaluation. -/
def basisPolynomial (a : Rates) {n : ℕ} (x : W n) : MvPolynomial (Fin n) ℂ :=
  MvPolynomial.C ((rowH a n x : ℂ)⁻¹) *
    MvPolynomial.bind₁ (fun i => -MvPolynomial.X i) (levelAlternantPolynomial a x)

theorem basisPolynomial_eval (a : Rates) {n : ℕ} (x : W n) (w : Fin n → ℂ) :
    MvPolynomial.eval w (basisPolynomial a x) = basis a x w := by
  rw [basisPolynomial, map_mul, MvPolynomial.eval_C]
  change (rowH a n x : ℂ)⁻¹ * MvPolynomial.eval₂Hom (RingHom.id ℂ) w
    (MvPolynomial.bind₁ (fun i : Fin n => -MvPolynomial.X i) (levelAlternantPolynomial a x)) = _
  rw [MvPolynomial.eval₂Hom_bind₁]
  simp only [map_neg, MvPolynomial.eval₂Hom_X']
  rw [basis, levelAlternant, div_eq_mul_inv, mul_comm]
  rfl

/-- Multiplying the polynomial by the two source normalizers recovers the
evaluation determinant for every spectral vector, including repeated nodes. -/
theorem basis_det (a : Rates) {n : ℕ} (x : W n) (w : Fin n → ℂ) :
    basis a x w * (rowH a n x : ℂ) * (Matrix.vandermonde (fun i => -w i)).det =
      (Matrix.of (fun i j : Fin n => p a (x.val j) (w i))).det := by
  have h := levelAlternant_factorization a x (fun i => -w i)
  simp only [neg_neg] at h
  rw [basis, div_mul_cancel₀ _ (rowH_cast_ne_zero a x), mul_comm]
  exact h.symm

theorem basis_eq_det_div (a : Rates) {n : ℕ} (x : W n) (w : Fin n → ℂ)
    (hw : Function.Injective w) :
    basis a x w = ((Matrix.of (fun i j : Fin n => p a (x.val j) (w i))).det /
      (Matrix.vandermonde (fun i => -w i)).det) / (rowH a n x : ℂ) := by
  have hinj : Function.Injective (fun i => -w i) := fun _ _ hi => hw (neg_injective hi)
  rw [basis, levelAlternant_agrees a x (fun i => -w i) hinj]
  simp only [neg_neg]

@[simp] theorem basis_zero (a : Rates) {n : ℕ} (x : W n) : basis a x 0 = 1 := by
  simpa [basis, levelAlternant_at_zero] using div_self (rowH_cast_ne_zero a x)

theorem basis_permute (a : Rates) {n : ℕ} (x : W n) (w : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) : basis a x (w ∘ σ) = basis a x w := by
  unfold basis
  rw [← levelAlternant_permute a x (fun i => -w i) σ]
  rfl

theorem levelAlternant_eq_branching_complex (a : Rates) {n : ℕ} (x : W n) (u : Fin n → ℂ) :
    levelAlternant a x u = branchingLevelWeight (fun k => (a.atSite k : ℂ)⁻¹) n x u := by
  rw [levelAlternant, levelAlternantPolynomial_eq_branching, map_branchingLevelWeight]
  simp only [Function.comp_def, MvPolynomial.eval_C, MvPolynomial.eval_X]

private theorem branch_zero_eq_weightedLink (a : Rates) {n : ℕ} (y : W (n + 1)) (x : W n)
    (hx : x ∈ interlacingRows y) :
    levelBranch (fun k => (a.atSite k : ℂ)⁻¹) 0 y x = (weightedLink a y x : ℂ) := by
  rw [weightedLink, ite_eq_left ((mem_interlacingRows y x).mp hx)]
  push_cast
  simp [levelBranch, segmentProduct]

/-- Equation (118). There are `n` variables on the lower row and one
additional zero on the upper row. -/
theorem basis_append_zero (a : Rates) {n : ℕ} (y : W (n + 1)) (w : Fin n → ℂ) :
    basis a y (Fin.snoc w 0) = ∑ x ∈ interlacingRows y, (rowLink a y x : ℂ) * basis a x w := by
  unfold basis
  rw [levelAlternant_eq_branching_complex, branchingLevelWeight, Fin.snoc_last, neg_zero,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x hx
  rw [branch_zero_eq_weightedLink a y x hx, levelAlternant_eq_branching_complex, rowLink]
  have hw : ((fun i => -Fin.snoc w 0 i) ∘ Fin.castSucc) = (fun i => -w i) := by
    funext i
    simp only [Function.comp_apply, Fin.snoc_castSucc]
  rw [hw]
  push_cast
  field_simp [rowH_cast_ne_zero a x]

theorem basis_append_zero_tsum (a : Rates) {n : ℕ} (y : W (n + 1)) (w : Fin n → ℂ) :
    basis a y (Fin.snoc w 0) = ∑' x, (rowLink a y x : ℂ) * basis a x w := by
  rw [basis_append_zero, tsum_eq_sum (s := interlacingRows y)]
  intro x hx
  have hn := (mem_interlacingRows y x).not.mp hx
  simp [rowLink, weightedLink, hn]

private theorem packed_interlacingRows (n : ℕ) :
    interlacingRows (packedRow (n + 1)) = {packedRow n} := by
  ext x
  rw [mem_interlacingRows, Finset.mem_singleton]
  constructor
  · intro h
    apply Subtype.ext
    funext i
    have hi := h i
    change i.val ≤ x.val i ∧ x.val i < i.val + 1 at hi
    change x.val i = i.val
    omega
  · rintro rfl i
    exact ⟨le_rfl, Nat.lt_succ_self i.val⟩

/-- The fully packed row contributes the constant one to (122). -/
@[simp] theorem basis_packed (a : Rates) (n : ℕ) (w : Fin n → ℂ) :
    basis a (packedRow n) w = 1 := by
  have h (u : Fin n → ℂ) : levelAlternant a (packedRow n) u = (rowH a n (packedRow n) : ℂ) := by
    clear w
    induction n with
    | zero => rw [levelAlternant_eq_branching_complex, branchingLevelWeight, rowH_zero]; norm_num
    | succ n ih =>
      rw [levelAlternant_eq_branching_complex, branchingLevelWeight, rowH_succ,
        packed_interlacingRows, Finset.sum_singleton, Finset.sum_singleton]
      rw [← levelAlternant_eq_branching_complex, ih]
      push_cast
      simp [levelBranch, packedRow]
  rw [basis, h, div_self (rowH_cast_ne_zero a (packedRow n))]

/-- On a one-particle row the basis is exactly the source polynomial `p_x`. -/
theorem basis_one (a : Rates) (x : W 1) (w : Fin 1 → ℂ) : basis a x w = p a (x.val 0) (w 0) := by
  unfold basis
  rw [levelAlternant_eq_branching_complex, branchingLevelWeight, rowH_one]
  have h : interlacingRows x = {packedRow 0} := by
    ext y
    rw [mem_interlacingRows, Finset.mem_singleton]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ i => Fin.elim0 i⟩
  rw [h, Finset.sum_singleton]
  simp only [levelBranch, branchingLevelWeight, Finset.univ_eq_empty, Finset.prod_empty,
    mul_one, Complex.ofReal_one, div_one]
  simp [segmentProduct, p, Nat.Ico_zero_eq_range, div_eq_mul_inv, sub_eq_add_neg, mul_comm]

end GraphDuality
end InhomogeneousModels
