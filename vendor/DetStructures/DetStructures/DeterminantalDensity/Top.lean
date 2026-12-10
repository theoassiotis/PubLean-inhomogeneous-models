module
public import DetStructures.DeterminantalDensity.Links
public import Mathlib.LinearAlgebra.Matrix.Block

/-! The actual contour Psi determinant in descending degree is a positive
constant times the packed-source birth determinant. Finite source coefficients
and row reversal account for every sign. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.DeterminantalDensity

/-- Actual finite coefficients of powers of the negative birth generator. -/
def sourceCoeff (E : Environment) : ℕ → ℕ → ℕ → ℝ
  | 0 => delta
  | i + 1 => fun l k => E.rate l * (sourceCoeff E i l k - sourceCoeff E i (l + 1) k)

/-- The positive absolute value of the leading source coefficient. -/
def leadingAbs (E : Environment) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | i + 1 => fun l => E.rate l * leadingAbs E i (l + 1)

theorem leadingAbs_pos (E : Environment) (i l : ℕ) : 0 < leadingAbs E i l := by
  induction i generalizing l with
  | zero => exact zero_lt_one
  | succ i ih => exact mul_pos (E.rate_pos l) (ih (l + 1))

theorem leadingAbs_prod (E : Environment) (i l : ℕ) :
    leadingAbs E i l = ∏ k : Fin i, E.rate (l + k.val) := by
  induction i generalizing l with
  | zero => simp [leadingAbs]
  | succ i ih =>
    simp only [leadingAbs, Fin.prod_univ_succ, ih, Fin.val_zero, add_zero, Fin.val_succ]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    congr 1
    omega

theorem sourceCoeff_zero_of_upper (E : Environment) (i l k : ℕ) (hk : l + i < k) :
    sourceCoeff E i l k = 0 := by
  induction i generalizing l with
  | zero => simp [sourceCoeff, delta, show l ≠ k by omega]
  | succ i ih =>
    simp only [sourceCoeff]
    rw [ih l (by omega), ih (l + 1) (by omega)]
    ring

theorem sourceCoeff_diagonal (E : Environment) (i l : ℕ) :
    sourceCoeff E i l (l + i) = (-1 : ℝ) ^ i * leadingAbs E i l := by
  induction i generalizing l with
  | zero => simp [sourceCoeff, delta, leadingAbs]
  | succ i ih =>
    have hz := sourceCoeff_zero_of_upper E i l (l + (i + 1)) (by omega)
    have he : l + (i + 1) = (l + 1) + i := by omega
    simp only [sourceCoeff]
    rw [hz, he, ih]
    simp only [leadingAbs, pow_succ]
    ring

/-- The finite coefficient expansion is proved directly from `birthPower`. -/
theorem birthPower_expansion (E : Environment) (t : ℝ) (i l B x : ℕ) (hB : l + i < B) :
    BO.birthPower E t i l x =
      ∑ k ∈ Finset.range B, (sourceCoeff E i l k : ℂ) * (birth E t k x : ℂ) := by
  induction i generalizing l with
  | zero =>
    simp only [BO.birthPower, sourceCoeff, delta]
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hl
      exact (hl (Finset.mem_range.mpr (by omega))).elim
  | succ i ih =>
    simp only [BO.birthPower]
    rw [ih l (by omega), ih (l + 1) (by omega)]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [sourceCoeff, Complex.ofReal_mul, Complex.ofReal_sub]
    ring

/-- The positive source-dependent determinant constant. -/
def topConstant (E : Environment) (N : ℕ) : ℝ := ∏ i : Fin N, leadingAbs E i.val 0

theorem topConstant_pos (E : Environment) (N : ℕ) : 0 < topConstant E N :=
  Finset.prod_pos (fun i _ => leadingAbs_pos E i.val 0)

/-- The source coefficient matrix has its independently computed diagonal. -/
def sourceMatrix (E : Environment) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i k => (sourceCoeff E i.val 0 k.val : ℂ)

theorem sourceMatrix_det (E : Environment) (N : ℕ) :
    (sourceMatrix E N).det =
      (∏ i : Fin N, (-1 : ℂ) ^ i.val) * (topConstant E N : ℂ) := by
  have ht : (sourceMatrix E N).IsLowerTriangular := by
    intro i k hik
    change i < k at hik
    simp only [sourceMatrix, sourceCoeff_zero_of_upper E i.val 0 k.val (by simpa using hik),
      Complex.ofReal_zero]
  rw [Matrix.det_of_isLowerTriangular _ ht]
  simp only [sourceMatrix, show ∀ i : Fin N, sourceCoeff E i.val 0 i.val =
    (-1 : ℝ) ^ i.val * leadingAbs E i.val 0 from fun i => by
      simpa using sourceCoeff_diagonal E i.val 0,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    Finset.prod_mul_distrib, topConstant, Complex.ofReal_prod]

/-- Reversal contributes exactly the product of the row-degree signs. -/
theorem sign_rev (N : ℕ) :
    ((Equiv.Perm.sign (@Fin.revPerm N) : ℤˣ) : ℂ) = ∏ i : Fin N, (-1 : ℂ) ^ i.val := by
  induction N with
  | zero =>
    have he : @Fin.revPerm 0 = 1 := Subsingleton.elim _ _
    rw [he]
    simp
  | succ n ih =>
    have he : @Fin.revPerm (n + 1) =
        Equiv.Perm.decomposeFin.symm (0, @Fin.revPerm n) * finRotate (n + 1) := by
      ext i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp
      · simp [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_succ]
        omega
    rw [he, map_mul]
    simp only [Equiv.Perm.decomposeFin.symm_sign, ite_true, one_mul, Units.val_mul,
      Int.cast_mul, sign_finRotate, Nat.add_sub_cancel]
    rw [ih, Fin.prod_univ_castSucc]
    simp

/-- The paper's descending degree matrix of the actual outer contours. -/
def psiMatrix (E : Environment) (t R : ℝ) {N : ℕ} (x : Row N) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => BO.Psi E t R i.rev.val (x j)

/-- Exact top determinant conversion to the actual packed birth determinant. -/
theorem psiMatrix_det (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R : ℝ) (hR : E.upper < R)
    {N : ℕ} (x : Row N) :
    (psiMatrix E t R x).det = (topConstant E N : ℂ) *
      (karlinMcGregor E N t (fun i => i.val) x : ℂ) := by
  let A : Matrix (Fin N) (Fin N) ℂ := fun i j => BO.birthPower E t i.val 0 (x j)
  let B : Matrix (Fin N) (Fin N) ℂ := fun k j => (birth E t k.val (x j) : ℂ)
  have hA : A = sourceMatrix E N * B := by
    ext i j
    rw [Matrix.mul_apply]
    change BO.birthPower E t i.val 0 (x j) = _
    rw [birthPower_expansion E t i.val 0 N (x j) (by simp)]
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  have hpsi : psiMatrix E t R x = A.submatrix Fin.revPerm id := by
    ext i j
    exact BO.Psi_eq_birthPower E t ht R hR i.rev.val (x j)
  rw [hpsi, Matrix.det_permute, hA, Matrix.det_mul, sourceMatrix_det, sign_rev]
  have hs : (∏ i : Fin N, (-1 : ℂ) ^ i.val) * (∏ i : Fin N, (-1 : ℂ) ^ i.val) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hB : B.det = (karlinMcGregor E N t (fun i => i.val) x : ℂ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  rw [hB]
  calc
    _ = ((∏ i : Fin N, (-1 : ℂ) ^ i.val) * (∏ i : Fin N, (-1 : ℂ) ^ i.val)) *
      (topConstant E N : ℂ) * (karlinMcGregor E N t (fun i => i.val) x : ℂ) := by ring
    _ = _ := by rw [hs, one_mul]

/-- The constant is explicitly the product of the positive diagonal magnitudes. -/
theorem topConstant_prod (E : Environment) (N : ℕ) :
    topConstant E N = ∏ i : Fin N, ∏ k : Fin i.val, E.rate k.val := by
  simp only [topConstant, leadingAbs_prod, zero_add]

theorem birthPower_im (E : Environment) (t : ℝ) (i l x : ℕ) :
    (BO.birthPower E t i l x).im = 0 := by
  induction i generalizing l with
  | zero => simp [BO.birthPower]
  | succ i ih => simp [BO.birthPower, ih]

/-- Each actual outer contour is real, by its proved finite birth expansion. -/
theorem Psi_im (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R : ℝ) (hR : E.upper < R)
    (i x : ℕ) : (BO.Psi E t R i x).im = 0 := by
  rw [BO.Psi_eq_birthPower E t ht R hR]
  exact birthPower_im E t i 0 x

/-- Real matrix supplied to finite real determinantal-ensemble algebra. -/
def psiRealMatrix (E : Environment) (t R : ℝ) {N : ℕ} (x : Row N) :
    Matrix (Fin N) (Fin N) ℝ := fun i j => (BO.Psi E t R i.rev.val (x j)).re

theorem psiRealMatrix_map (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R : ℝ) (hR : E.upper < R)
    {N : ℕ} (x : Row N) :
    (psiRealMatrix E t R x).map Complex.ofRealHom = psiMatrix E t R x := by
  ext i j
  apply Complex.ext <;> simp [psiRealMatrix, psiMatrix, Psi_im E t ht R hR]

theorem psiRealMatrix_det (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R : ℝ) (hR : E.upper < R)
    {N : ℕ} (x : Row N) :
    (psiRealMatrix E t R x).det = (psiMatrix E t R x).det.re := by
  have hm := RingHom.map_det Complex.ofRealHom (psiRealMatrix E t R x)
  change ((psiRealMatrix E t R x).det : ℂ) =
    ((psiRealMatrix E t R x).map Complex.ofRealHom).det at hm
  rw [psiRealMatrix_map E t ht R hR] at hm
  simpa using congrArg Complex.re hm

end DetStructures.DeterminantalDensity
