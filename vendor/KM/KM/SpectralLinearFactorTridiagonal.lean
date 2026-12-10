module

public import KM.SignedCountableCauchyBinet
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg

/-! Total nonnegativity of weakly diagonally dominant nonnegative
tridiagonal matrices with positive superdiagonal. Used in §9.2 of
arXiv:1709.10444v2. The bidiagonal factorization keeps the weak dominance
boundary without a perturbation or a limiting argument. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Matrix

namespace KM.SpectralLinearFactorTridiagonal

def upperBidiagonal (d u : ℕ → ℝ) : Matrix ℕ ℕ ℝ :=
  fun i j => if i = j then d i else if i+1 = j then u i else 0

def lowerBidiagonal (l : ℕ → ℝ) : Matrix ℕ ℕ ℝ :=
  fun i j => if i = j then 1 else if j+1 = i then l i else 0

def tridiagonal (l d u : ℕ → ℝ) : Matrix ℕ ℕ ℝ :=
  fun i j => (if i = j then d i else 0) +
    (if i+1 = j then u i else 0) + (if j+1 = i then l i else 0)

private theorem upper_nonneg {d u : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) (hu : ∀ i, 0 ≤ u i)
    (i j : ℕ) : 0 ≤ upperBidiagonal d u i j := by
  unfold upperBidiagonal
  split_ifs <;> first | exact hd i | exact hu i | exact le_rfl

private theorem upper_support {d u : ℕ → ℝ} {i j : ℕ}
    (h : upperBidiagonal d u i j ≠ 0) : i ≤ j ∧ j ≤ i+1 := by
  unfold upperBidiagonal at h
  split_ifs at h
  · omega
  · omega
  · exact (h rfl).elim

/-- An increasing minor of a nonnegative upper bidiagonal matrix has
no nonzero Leibniz summand with an inversion. -/
theorem upper_isTotallyNonneg {d u : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) (hu : ∀ i, 0 ≤ u i) :
    (upperBidiagonal d u).IsTotallyNonneg := by
  classical
  intro n rows cols hrows hcols
  rw [← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_nonneg
  intro σ _
  by_cases hzero : ∏ i : Fin n, ((upperBidiagonal d u).submatrix rows cols)ᵀ (σ i) i = 0
  · rw [hzero, mul_zero]
  · have hs (i : Fin n) :
        rows i ≤ cols (σ i) ∧ cols (σ i) ≤ rows i+1 :=
      upper_support ((Finset.prod_ne_zero_iff.mp hzero) i (Finset.mem_univ i))
    have hmono : StrictMono σ := by
      intro i j hij
      by_contra! h
      have hσ : σ j < σ i := lt_of_le_of_ne h
        (fun he => (ne_of_lt hij) (σ.injective he.symm))
      have hcols' := hcols hσ
      have hrows' := hrows hij
      have hi := (hs i).2
      have hj := (hs j).1
      omega
    have hid : σ = 1 := Equiv.ext fun i => congrFun hmono.eq_id i
    subst σ
    simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply,
      Matrix.transpose_apply, Matrix.submatrix_apply]
    exact Finset.prod_nonneg fun i _ => upper_nonneg hd hu _ _

theorem lower_isTotallyNonneg {l : ℕ → ℝ} (hl : ∀ i, 0 ≤ l i) :
    (lowerBidiagonal l).IsTotallyNonneg := by
  have h : lowerBidiagonal l = (upperBidiagonal (fun _ => 1) (fun i => l (i+1)))ᵀ := by
    ext i j
    simp only [lowerBidiagonal, Matrix.transpose_apply, upperBidiagonal, eq_comm (a := j)]
    split_ifs with he hs
    · rfl
    · rw [hs]
    · rfl
  rw [h]
  exact (upper_isTotallyNonneg (fun _ => zero_le_one) (fun i => hl (i+1))).transpose

def pivot (l d u : ℕ → ℝ) : ℕ → ℝ
  | 0 => d 0
  | n+1 => d (n+1) - l (n+1) * (u n / pivot l d u n)

private theorem upper_le_pivot {l d u : ℕ → ℝ} (hl : ∀ i, 0 ≤ l i)
    (hu : ∀ i, 0 < u i) (hdom : ∀ i, l i + u i ≤ d i) (i : ℕ) :
    u i ≤ pivot l d u i := by
  induction i with
  | zero => exact (le_add_of_nonneg_left (hl 0)).trans (hdom 0)
  | succ i ih =>
    have hp : 0 < pivot l d u i := (hu i).trans_le ih
    have hr : u i / pivot l d u i ≤ 1 := (div_le_one hp).mpr ih
    have hb := mul_le_mul_of_nonneg_left hr (hl (i+1))
    simp only [mul_one] at hb
    rw [pivot]
    linarith [hdom (i+1)]

private theorem row_product {l d u : ℕ → ℝ} {i j : ℕ} (hp : ∀ i, 0 < pivot l d u i) :
    HasSum (fun k => lowerBidiagonal (fun r => l r / pivot l d u (r-1)) i k *
      upperBidiagonal (pivot l d u) u k j) (tridiagonal l d u i j) := by
  cases i with
  | zero =>
    have h := hasSum_ite_eq (0 : ℕ) (upperBidiagonal (pivot l d u) u 0 j)
    have hfun : (fun k => lowerBidiagonal (fun r => l r / pivot l d u (r-1)) 0 k *
        upperBidiagonal (pivot l d u) u k j) =
        fun k => if k = 0 then upperBidiagonal (pivot l d u) u 0 j else 0 := by
      funext k
      by_cases hk : k = 0
      · subst k
        simp [lowerBidiagonal]
      · simp [lowerBidiagonal, hk, Ne.symm hk]
    rw [hfun]
    convert h using 1
    unfold tridiagonal upperBidiagonal
    simp only [pivot, Nat.zero_add, Nat.succ_ne_zero, ite_false, add_zero]
    split_ifs <;> first | omega | ring
  | succ i =>
    let L := lowerBidiagonal (fun r => l r / pivot l d u (r-1))
    let U := upperBidiagonal (pivot l d u) u
    let c := l (i+1) / pivot l d u i
    have h := (hasSum_ite_eq (i+1) (U (i+1) j)).add (hasSum_ite_eq i (c * U i j))
    have hfun : (fun k => L (i+1) k * U k j) =
        (fun k => if k = i+1 then U (i+1) j else 0) +
        (fun k => if k = i then c * U i j else 0) := by
      funext k
      simp only [Pi.add_apply]
      by_cases hk : k = i+1
      · subst k
        simp [L, lowerBidiagonal]
      · by_cases hi : k = i
        · subst k
          simp [L, c, lowerBidiagonal]
        · simp [L, lowerBidiagonal, hk, Ne.symm hk, hi]
    change HasSum (fun k => L (i+1) k * U k j) _
    rw [hfun]
    convert h using 1
    dsimp only [c, U]
    unfold tridiagonal upperBidiagonal
    simp only [pivot]
    split_ifs <;> first
      | omega
      | ring; done
      | rw [div_mul_cancel₀ _ (hp i).ne']; ring

/-- Every ordered minor is nonnegative. The diagonal-dominance inequality
may be an equality, since all pivots dominate the positive superdiagonal. -/
theorem isTotallyNonneg {l d u : ℕ → ℝ} (hl : ∀ i, 0 ≤ l i) (hu : ∀ i, 0 < u i)
    (hdom : ∀ i, l i + u i ≤ d i) : (tridiagonal l d u).IsTotallyNonneg := by
  intro n rows cols hrows hcols
  have hp (i : ℕ) : 0 < pivot l d u i := (hu i).trans_le (upper_le_pivot hl hu hdom i)
  let L := lowerBidiagonal (fun r => l r / pivot l d u (r-1))
  let U := upperBidiagonal (pivot l d u) u
  have hL : L.IsTotallyNonneg := lower_isTotallyNonneg fun i => div_nonneg (hl i) (hp _).le
  have hU : U.IsTotallyNonneg := upper_isTotallyNonneg (fun i => (hp i).le) (fun i => (hu i).le)
  let A : Matrix (Fin n) ℕ ℝ := Matrix.of fun i k => L (rows i) k
  let B : Matrix ℕ (Fin n) ℝ := Matrix.of fun k j => U k (cols j)
  have hs := SignedCountableCauchyBinet.determinant_comp A B
    ((tridiagonal l d u).submatrix rows cols) (fun i j => row_product (i := rows i) (j := cols j) hp)
  rw [← hs.tsum_eq]
  apply tsum_nonneg
  intro x
  have hleft :
      (Matrix.of fun i j => A i (x.val j)).det = (L.submatrix rows x.val).det := rfl
  have hright :
      (Matrix.of fun i j => B (x.val i) j).det = (U.submatrix x.val cols).det := rfl
  rw [SignedCountableCauchyBinet.minorProduct, hleft, hright]
  exact mul_nonneg (hL hrows x.property) (hU x.property hcols)

end KM.SpectralLinearFactorTridiagonal
