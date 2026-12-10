module

public import InhomogeneousModels.BridgeRHPAnalyticBoundsProducts
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Algebra of the scalar Riemann–Hilbert transformations of Proposition 13.16.
The symbols in this module stand for the point evaluations of the shifted
polynomials and factorization. Both auxiliary circles are counterclockwise. -/
@[expose] public section

noncomputable section
open scoped Matrix.Norms.Operator

namespace InhomogeneousModels.BridgeRHP

abbrev ScalarMatrix := Matrix (Fin 2) (Fin 2) ℂ

def mat2 (a b c d : ℂ) : ScalarMatrix := !![a, b; c, d]

@[simp] theorem mat2_00 (a b c d : ℂ) : mat2 a b c d 0 0 = a := rfl
@[simp] theorem mat2_01 (a b c d : ℂ) : mat2 a b c d 0 1 = b := rfl
@[simp] theorem mat2_10 (a b c d : ℂ) : mat2 a b c d 1 0 = c := rfl
@[simp] theorem mat2_11 (a b c d : ℂ) : mat2 a b c d 1 1 = d := rfl

private theorem mat2_mul (a b c d e f g h : ℂ) :
    mat2 a b c d * mat2 e f g h = mat2 (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem mat2_one : mat2 1 0 0 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp] theorem mat2_zero : mat2 0 0 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

def upper (u : ℂ) : ScalarMatrix := mat2 1 u 0 1

def lower (u : ℂ) : ScalarMatrix := mat2 1 0 u 1

def upperDeviation (u : ℂ) : ScalarMatrix := mat2 0 u 0 0

def lowerDeviation (u : ℂ) : ScalarMatrix := mat2 0 0 u 0

def firstColumn : ScalarMatrix := mat2 1 0 0 0

def secondColumn : ScalarMatrix := mat2 0 0 0 1

@[simp] theorem upper_eq_one_add (u : ℂ) : upper u = 1 + upperDeviation u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, upperDeviation]

@[simp] theorem lower_eq_one_add (u : ℂ) : lower u = 1 + lowerDeviation u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower, lowerDeviation]

@[simp] theorem upperDeviation_firstColumn (u : ℂ) : upperDeviation u * firstColumn = 0 := by
  simp [upperDeviation, firstColumn, mat2_mul]

@[simp] theorem firstColumn_upperDeviation (u : ℂ) : firstColumn * upperDeviation u = upperDeviation u := by
  simp [upperDeviation, firstColumn, mat2_mul]

@[simp] theorem upperDeviation_secondColumn (u : ℂ) : upperDeviation u * secondColumn = upperDeviation u := by
  simp [upperDeviation, secondColumn, mat2_mul]

@[simp] theorem lowerDeviation_secondColumn (u : ℂ) : lowerDeviation u * secondColumn = 0 := by
  simp [lowerDeviation, secondColumn, mat2_mul]

@[simp] theorem secondColumn_lowerDeviation (u : ℂ) : secondColumn * lowerDeviation u = lowerDeviation u := by
  simp [lowerDeviation, secondColumn, mat2_mul]

@[simp] theorem lowerDeviation_firstColumn (u : ℂ) : lowerDeviation u * firstColumn = lowerDeviation u := by
  simp [lowerDeviation, firstColumn, mat2_mul]

@[simp] theorem lower_mul (u v : ℂ) : lower u * lower v = lower (u+v) := by
  simp [lower, mat2_mul, add_comm]

@[simp] theorem lower_zero : lower 0 = 1 := mat2_one

/-- Step 1 diagonal normalization. `P` and `Q` denote `p_M` and `p_(M+N)`. -/
def normalize (P Q : ℂ) : ScalarMatrix := mat2 (P/Q) 0 0 (Q/P)

/-- Jump of the normalized `X` across the unit circle. -/
def normalizedJump (P Q F : ℂ) : ScalarMatrix := mat2 (Q/P) (F/P) 0 (P/Q)

theorem normalize_mul_jump {P Q : ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) (F : ℂ) :
    normalize P Q * normalizedJump P Q F = upper (F/Q) := by
  unfold normalize normalizedJump upper
  rw [mat2_mul]
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  congr 1 <;> field_simp

/-- The single jump left on the unit circle after opening the lenses. -/
def centralJump (P F : ℂ) : ScalarMatrix := mat2 0 (F/P) (-P/F) 0

def innerLens (Q F : ℂ) : ScalarMatrix := lower (-Q/F)

def outerLens (P Q F : ℂ) : ScalarMatrix := lower (P^2/(Q*F))

/-- Step 2 factorization of the unit-circle jump. -/
theorem normalizedJump_mul_innerLens {P Q F : ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hF : F ≠ 0) : normalizedJump P Q F * innerLens Q F =
      outerLens P Q F * centralJump P F := by
  simp only [normalizedJump, innerLens, outerLens, centralJump, lower, mat2_mul,
    zero_mul, mul_zero, add_zero, zero_add, one_mul]
  congr 1 <;> field_simp <;> simp

/-- Step 3 model for the unit-circle jump, respectively on the two sides. -/
def modelInner (A S : ℂ) : ScalarMatrix := mat2 0 (A*S) (-(A*S)⁻¹) 0

def modelOuter (A P S : ℂ) : ScalarMatrix := mat2 (A*P/S) 0 0 (S/(A*P))

/-- The scalar factorization `F = S₊ S₋` exactly solves the central jump. -/
theorem modelOuter_mul_centralJump {A P Sp Sm : ℂ} (hA : A ≠ 0) (hP : P ≠ 0)
    (hSp : Sp ≠ 0) (hSm : Sm ≠ 0) : modelOuter A P Sm * centralJump P (Sp*Sm) =
      modelInner A Sp := by
  simp only [modelOuter, centralJump, modelInner, mat2_mul, zero_mul, mul_zero, add_zero, zero_add]
  congr 1 <;> field_simp

theorem modelInner_mul_self {A S : ℂ} (hA : A ≠ 0) (hS : S ≠ 0) :
    modelInner A S * (-modelInner A S) = 1 := by
  rw [mul_neg]
  have h : modelInner A S * modelInner A S = mat2 (-1) 0 0 (-1) := by
    simp only [modelInner, mat2_mul, zero_mul, mul_zero, zero_add, add_zero]
    congr 1 <;> field_simp
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Inverse of the inner model. -/
theorem modelInner_inv {A S : ℂ} (hA : A ≠ 0) (hS : S ≠ 0) :
    (modelInner A S)⁻¹ = -modelInner A S :=
  Matrix.inv_eq_right_inv (modelInner_mul_self hA hS)

/-- Inverse of the outer model. -/
theorem modelOuter_inv {A P S : ℂ} (hA : A ≠ 0) (hP : P ≠ 0) (hS : S ≠ 0) :
    (modelOuter A P S)⁻¹ = mat2 (S/(A*P)) 0 0 (A*P/S) := by
  apply Matrix.inv_eq_right_inv
  simp only [modelOuter, mat2_mul, mul_zero, zero_mul, add_zero]
  have h : A*P/S*(S/(A*P)) = 1 := by field_simp
  rw [h, mul_comm (S/(A*P)), h, zero_add, mat2_one]

/-- The CCW inner jump is conjugate to a strictly upper triangular deviation.
The sign comes from passing from the inner lens back to the interior formula. -/
theorem conjugate_inner {A S : ℂ} (hA : A ≠ 0) (hS : S ≠ 0) (Q F : ℂ) :
    modelInner A S * lower (Q/F) * (modelInner A S)⁻¹ = upper (-(A*S)^2 * (Q/F)) := by
  have hI : (-modelInner A S) = mat2 0 (-(A*S)) ((A*S)⁻¹) 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [modelInner]
  rw [modelInner_inv hA hS, hI]
  simp only [modelInner, lower, upper, mat2_mul, zero_mul, mul_zero, add_zero, zero_add, mul_one]
  have hU : (A*S)*(A*S)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero hA hS)
  rw [hU]
  congr 1 <;> field_simp

/-- Conjugation of the outer jump by the model, with its exact rate scaling. -/
theorem conjugate_outer {A P Q S F : ℂ} (hA : A ≠ 0) (hP : P ≠ 0) (hS : S ≠ 0) :
    modelOuter A P S * outerLens P Q F * (modelOuter A P S)⁻¹ =
      lower ((S/(A*P))^2 * (P^2/(Q*F))) := by
  rw [modelOuter_inv hA hP hS]
  simp only [modelOuter, outerLens, lower, mat2_mul, zero_mul, mul_zero, add_zero,
    zero_add, mul_one]
  congr 1 <;> field_simp

/-- Undo the normalization on the exterior domain. -/
theorem modelOuter_mul_undo {A P Q S : ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    modelOuter A P S * normalize Q P = modelOuter A Q S := by
  simp only [modelOuter, normalize, mat2_mul, zero_mul, mul_zero, add_zero, zero_add]
  congr 1 <;> field_simp

/-- The large rate products cancel exactly in the mixed inner/outer
reproducing numerator. This identity holds before taking the limit. -/
theorem normalized_product_21 {A Q Sm Sp : ℂ} (hA : A ≠ 0) (hQ : Q ≠ 0)
    (hSm : Sm ≠ 0) (hSp : Sp ≠ 0) (B : ScalarMatrix) :
    ((modelOuter A Q Sm)⁻¹ * B * modelInner A Sp) 1 0 / Q =
      -(B 1 1)/(Sm*Sp) := by
  rw [modelOuter_inv hA hQ hSm]
  simp only [modelInner, Matrix.mul_apply, Fin.sum_univ_two, mat2_10, mat2_11,
    mat2_00, zero_mul, mul_zero, zero_add]
  field_simp


theorem modelInner_mul_inv {A S : ℂ} (hA : A ≠ 0) (hS : S ≠ 0) :
    modelInner A S * (modelInner A S)⁻¹ = 1 := by
  rw [modelInner_inv hA hS]
  exact modelInner_mul_self hA hS

theorem modelOuter_mul_inv {A P S : ℂ} (hA : A ≠ 0) (hP : P ≠ 0) (hS : S ≠ 0) :
    modelOuter A P S * (modelOuter A P S)⁻¹ = 1 := by
  rw [modelOuter_inv hA hP hS]
  simp only [modelOuter, mat2_mul, zero_mul, mul_zero, add_zero, zero_add]
  have h : A*P/S*(S/(A*P)) = 1 := by field_simp
  rw [h, mul_comm (S/(A*P)), h, mat2_one]

theorem normalize_mul_modelOuter_inv {A P Q S : ℂ} (hA : A ≠ 0) (hP : P ≠ 0)
    (hQ : Q ≠ 0) (hS : S ≠ 0) : normalize P Q * (modelOuter A P S)⁻¹ =
      (modelOuter A Q S)⁻¹ := by
  rw [modelOuter_inv hA hP hS, modelOuter_inv hA hQ hS]
  simp only [normalize, mat2_mul, zero_mul, mul_zero, add_zero, zero_add]
  congr 1 <;> field_simp

theorem centralJump_mul_modelInner_inv {A P Sp Sm : ℂ} (hA : A ≠ 0) (hP : P ≠ 0)
    (hSp : Sp ≠ 0) (hSm : Sm ≠ 0) :
    centralJump P (Sp*Sm) * (modelInner A Sp)⁻¹ = (modelOuter A P Sm)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← mul_assoc, modelOuter_mul_centralJump hA hP hSp hSm, modelInner_mul_inv hA hSp]

end InhomogeneousModels.BridgeRHP
