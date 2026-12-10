module
public import DetStructures.Uniformization.BoundsIndependence
public import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! Finite rectangular exponential intertwining and literal positive diagonal
gauges. The generator relation is the sole intertwining input. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix.Norms.Operator
namespace DetStructures.FiniteIntertwining

/-- A rectangular generator relation propagates to every matrix power. -/
theorem matrix_pow_intertwining {A Y : Type*} [Fintype A] [Fintype Y]
    [DecidableEq A] [DecidableEq Y] (L : Matrix Y A ℝ)
    (QA : Matrix A A ℝ) (QY : Matrix Y Y ℝ) (h : L * QA = QY * L) (k : ℕ) :
    L * QA ^ k = QY ^ k * L := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h,
      ← Matrix.mul_assoc, ← pow_succ]

/-- Rectangular finite generator intertwining implies exponential
intertwining at every real time. -/
theorem matrix_exp_intertwining {A Y : Type*} [Fintype A] [Fintype Y]
    [DecidableEq A] [DecidableEq Y] (L : Matrix Y A ℝ)
    (QA : Matrix A A ℝ) (QY : Matrix Y Y ℝ) (h : L * QA = QY * L) (t : ℝ) :
    L * NormedSpace.exp (t • QA) = NormedSpace.exp (t • QY) * L := by
  have ht : L * (t • QA) = (t • QY) * L := by
    rw [Matrix.mul_smul, Matrix.smul_mul, h]
  have hleft := (mulLeftLinearMap A ℝ L).toContinuousLinearMap.hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • QA))
  have hright := (mulRightLinearMap Y ℝ L).toContinuousLinearMap.hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • QY))
  apply hleft.unique
  convert! hright using 1
  funext k
  change L * ((k.factorial : ℝ)⁻¹ • (t • QA) ^ k) =
    ((k.factorial : ℝ)⁻¹ • (t • QY) ^ k) * L
  rw [Matrix.mul_smul, Matrix.smul_mul, matrix_pow_intertwining L _ _ ht k]

/-- The literal diagonal gauge, with the target weight divided by the source. -/
def gaugeMatrix {S : Type*} (h : S → ℝ) (M : Matrix S S ℝ) : Matrix S S ℝ :=
  fun x y => h y / h x * M x y

theorem gaugeMatrix_mul {S : Type*} [Fintype S] (h : S → ℝ)
    (hh : ∀ x, h x ≠ 0) (M N : Matrix S S ℝ) :
    gaugeMatrix h (M * N) = gaugeMatrix h M * gaugeMatrix h N := by
  ext x y
  simp only [gaugeMatrix, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  field_simp [hh z]

theorem gaugeMatrix_one {S : Type*} [DecidableEq S] (h : S → ℝ)
    (hh : ∀ x, h x ≠ 0) : gaugeMatrix h (1 : Matrix S S ℝ) = 1 := by
  ext x y
  by_cases he : x = y
  · subst y
    simp [gaugeMatrix, hh x]
  · simp [gaugeMatrix, he]

theorem gaugeMatrix_pow {S : Type*} [Fintype S] [DecidableEq S] (h : S → ℝ)
    (hh : ∀ x, h x ≠ 0) (M : Matrix S S ℝ) (k : ℕ) :
    gaugeMatrix h (M ^ k) = gaugeMatrix h M ^ k := by
  induction k with
  | zero => simpa using gaugeMatrix_one h hh
  | succ k ih => rw [pow_succ, gaugeMatrix_mul h hh, ih, pow_succ]

/-- Gauging is a linear operation on the finite matrix space. -/
def gaugeLinearMap {S : Type*} (h : S → ℝ) : Matrix S S ℝ →ₗ[ℝ] Matrix S S ℝ where
  toFun := gaugeMatrix h
  map_add' M N := by ext x y; simp [gaugeMatrix, mul_add]
  map_smul' a M := by ext x y; simp [gaugeMatrix]; ring

/-- The matrix exponential commutes with a genuine nonvanishing diagonal gauge. -/
theorem gaugeMatrix_exp {S : Type*} [Fintype S] [DecidableEq S] (h : S → ℝ)
    (hh : ∀ x, h x ≠ 0) (M : Matrix S S ℝ) :
    gaugeMatrix h (NormedSpace.exp M) = NormedSpace.exp (gaugeMatrix h M) := by
  have hl := (gaugeLinearMap h).toContinuousLinearMap.hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M)
  apply hl.unique
  convert! NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (gaugeMatrix h M) using 1
  funext k
  change gaugeMatrix h ((k.factorial : ℝ)⁻¹ • M ^ k) =
    (k.factorial : ℝ)⁻¹ • gaugeMatrix h M ^ k
  rw [← gaugeMatrix_pow h hh]
  ext x y
  simp [gaugeMatrix]
  ring

/-- A right-hand exponential relation already determines the finite
rectangular generator relation. Only nonnegative times are needed. -/
theorem generator_intertwining_of_nonneg_exp {A Y : Type*} [Fintype A] [Fintype Y]
    [DecidableEq A] [DecidableEq Y] (L : Matrix Y A ℝ)
    (QA : Matrix A A ℝ) (QY : Matrix Y Y ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → L * NormedSpace.exp (t • QA) = NormedSpace.exp (t • QY) * L) :
    L * QA = QY * L := by
  have hA : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • QA)) QA 0 := by
    simpa using hasDerivAt_exp_smul_const QA (0 : ℝ)
  have hY : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • QY)) QY 0 := by
    simpa using hasDerivAt_exp_smul_const QY (0 : ℝ)
  have hL := (mulLeftLinearMap A ℝ L).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hA
  have hR := (mulRightLinearMap Y ℝ L).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hY
  change HasDerivAt (fun t => L * NormedSpace.exp (t • QA)) (L * QA) 0 at hL
  change HasDerivAt (fun t => NormedSpace.exp (t • QY) * L) (QY * L) 0 at hR
  have hRw : HasDerivWithinAt (fun t : ℝ => NormedSpace.exp (t • QY) * L)
      (QY * L) (Set.Ici 0) 0 := hR.hasDerivWithinAt
  have hLw : HasDerivWithinAt (fun t : ℝ => L * NormedSpace.exp (t • QA))
      (L * QA) (Set.Ici 0) 0 := hL.hasDerivWithinAt
  have hRw' := hRw.congr_of_mem (fun t ht => h t ht) (Set.mem_Ici.mpr (le_refl 0))
  exact (hLw.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hRw'.derivWithin (uniqueDiffWithinAt_Ici 0))

@[simp] theorem gaugeMatrix_smul {S : Type*} (h : S → ℝ) (a : ℝ) (M : Matrix S S ℝ) :
    gaugeMatrix h (a • M) = a • gaugeMatrix h M := by
  ext x y
  simp [gaugeMatrix]
  ring

end DetStructures.FiniteIntertwining
