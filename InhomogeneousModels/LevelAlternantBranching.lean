module

public import InhomogeneousModels.RowDerivative
public import Mathlib.Algebra.BigOperators.Intervals

/-! The raw alternant branching identity from Section6.2,
arXiv:2310.18055v2. Positive variables u=-λ give factors 1+r_k*u.
All telescoping and determinant operations are performed in the coefficient
ring; the final cancellation needs only an integral domain and the explicitly
stated nonzero last-node products. -/
@[expose] public section
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels
namespace LevelAlternantBranching

variable {A : Type*} [CommRing A]

def segmentProduct (r : ℕ → A) (z : A) (lo hi : ℕ) : A :=
  ∏ k ∈ Finset.Ico lo hi, (1+r k*z)

@[simp] theorem segmentProduct_self (r : ℕ → A) (z : A) (lo : ℕ) :
    segmentProduct r z lo lo = 1 := by simp [segmentProduct]

theorem segmentProduct_succ (r : ℕ → A) (z : A) {lo hi : ℕ} (h : lo ≤ hi) :
    segmentProduct r z lo (hi+1) = segmentProduct r z lo hi * (1+r hi*z) :=
  Finset.prod_Ico_succ_top h _

theorem segmentProduct_concat (r : ℕ → A) (z : A) {lo mid hi : ℕ}
    (hlm : lo ≤ mid) (hmh : mid ≤ hi) :
    segmentProduct r z lo mid * segmentProduct r z mid hi = segmentProduct r z lo hi :=
  Finset.prod_Ico_consecutive _ hlm hmh

/-- Equation (92), after multiplying out the eigenfunction denominator.
This finite telescoping identity is valid over every commutative ring. -/
theorem segmentProduct_telescoping (r : ℕ → A) (a b : A) {lo hi : ℕ} (h : lo ≤ hi) :
    segmentProduct r a 0 hi - segmentProduct r b lo hi * segmentProduct r a 0 lo =
      (a-b) * ∑ m ∈ Finset.Ico lo hi,
        r m * segmentProduct r a 0 m * segmentProduct r b (m+1) hi := by
  induction hi, h using Nat.le_induction with
  | base => simp
  | succ hi h ih =>
    rw [segmentProduct_succ r a (Nat.zero_le _),segmentProduct_succ r b h,
      Finset.sum_Ico_succ_top h]
    have hs : (∑ m ∈ Finset.Ico lo hi,
        r m * segmentProduct r a 0 m * segmentProduct r b (m+1) (hi+1)) =
        (∑ m ∈ Finset.Ico lo hi,
          r m * segmentProduct r a 0 m * segmentProduct r b (m+1) hi) * (1+r hi*b) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m hm
      rw [segmentProduct_succ r b (Nat.succ_le_of_lt (Finset.mem_Ico.mp hm).2)]
      ring
    rw [hs]
    simp only [segmentProduct_self,mul_one]
    linear_combination (1+r hi*b)*ih

/-- The weighted adjacent-column difference used in the source alternant
calculation. No inverse of a segment product is introduced. -/
theorem segmentProduct_adjacent_difference (r : ℕ → A) (a b : A)
    {lo hi : ℕ} (h : lo ≤ hi) :
    segmentProduct r b 0 lo * segmentProduct r a 0 hi -
      segmentProduct r b 0 hi * segmentProduct r a 0 lo =
      (a-b) * segmentProduct r b 0 lo * ∑ m ∈ Finset.Ico lo hi,
        r m * segmentProduct r a 0 m * segmentProduct r b (m+1) hi := by
  have ht := segmentProduct_telescoping r a b h
  have hp := segmentProduct_concat r b (Nat.zero_le lo) h
  calc
    _ = segmentProduct r b 0 lo *
        (segmentProduct r a 0 hi - segmentProduct r b lo hi * segmentProduct r a 0 lo) := by
      rw [← hp]
      ring
    _ = _ := by rw [ht]; ring

/-- The raw evaluation matrix before Vandermonde normalization. -/
def rawMatrix {n : ℕ} (r : ℕ → A) (nodes : Fin n → A) (y : W n) :
    Matrix (Fin n) (Fin n) A := fun i j => segmentProduct r (nodes i) 0 (y.val j)

def intervalMatrix {n : ℕ} (r : ℕ → A) (nodes : Fin (n+1) → A) (y : W (n+1)) :
    Matrix (Fin n) (Fin n) A := fun i j =>
  ∑ m ∈ Finset.Ico (y.val j.castSucc) (y.val j.succ),
    r m * segmentProduct r (nodes i.castSucc) 0 m *
      segmentProduct r (nodes (Fin.last n)) (m+1) (y.val j.succ)

private theorem interlacing_strictMono {n : ℕ} (y : W (n+1))
    {x : Fin n → ℕ} (hx : Interlaces x y.val) : StrictMono x := by
  intro i j hij
  have hle : i.succ ≤ j.castSucc := by change i.val+1 ≤ j.val; exact hij
  exact (hx i).2.trans_le ((y.property.monotone hle).trans (hx j).1)

                                                                          
                                                      
theorem intervalMatrix_det (r : ℕ → A) {n : ℕ} (nodes : Fin (n+1) → A) (y : W (n+1)) :
    (intervalMatrix r nodes y).det =
      ∑ x ∈ interlacingRows y,
        (∏ i : Fin n, r (x.val i) *
          segmentProduct r (nodes (Fin.last n)) (x.val i+1) (y.val i.succ)) *
        (rawMatrix r (fun i => nodes i.castSucc) x).det := by
  let I : Fin n → Finset ℕ := fun j => Finset.Ico (y.val j.castSucc) (y.val j.succ)
  let F : Fin n → ℕ → (Fin n → A) := fun j m i =>
    (r m * segmentProduct r (nodes (Fin.last n)) (m+1) (y.val j.succ)) *
      segmentProduct r (nodes i.castSucc) 0 m
  have hexpand := (Matrix.detRowAlternating (n := Fin n) (R := A)).toMultilinearMap.map_sum_finset F I
  change (Matrix.det (fun j : Fin n => ∑ m ∈ I j, F j m)) =
    ∑ x ∈ Fintype.piFinset I, Matrix.det (fun j : Fin n => F j (x j)) at hexpand
  rw [← Matrix.det_transpose]
  have hmatrix : (intervalMatrix r nodes y).transpose = (fun j : Fin n => ∑ m ∈ I j, F j m) := by
    ext j i
    simp only [intervalMatrix,Matrix.transpose_apply,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro m _
    dsimp [F]
    ring
  rw [hmatrix,hexpand]
  have hlegal (x : Fin n → ℕ) (hx : x ∈ Fintype.piFinset I) : Interlaces x y.val :=
    fun j => Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hx j)
  apply Finset.sum_bij (fun x hx => (⟨x,interlacing_strictMono y (hlegal x hx)⟩ : W n))
  · intro x hx
    exact (mem_interlacingRows _ _).mpr (hlegal x hx)
  · intro x hx z hz he
    exact congrArg Subtype.val he
  · intro x hx
    have h := (mem_interlacingRows y x).mp hx
    exact ⟨x.val,Fintype.mem_piFinset.mpr (fun j => Finset.mem_Ico.mpr (h j)),Subtype.ext rfl⟩
  · intro x hx
    let B := rawMatrix r (fun i => nodes i.castSucc) (⟨x,interlacing_strictMono y (hlegal x hx)⟩ : W n)
    change Matrix.det (fun j i =>
      (r (x j) * segmentProduct r (nodes (Fin.last n)) (x j+1) (y.val j.succ)) * B.transpose j i) =
      (∏ j : Fin n, r (x j) * segmentProduct r (nodes (Fin.last n)) (x j+1) (y.val j.succ)) * B.det
    exact (Matrix.det_mul_column _ B.transpose).trans
      (congrArg (fun d => (∏ j : Fin n, r (x j) *
        segmentProduct r (nodes (Fin.last n)) (x j+1) (y.val j.succ)) * d) (Matrix.det_transpose B))


/-- Cumulative column weights allow adjacent differences without division. -/
def columnFactor {n : ℕ} (r : ℕ → A) (nodes : Fin (n+1) → A) (y : W (n+1)) (k : ℕ) : A :=
  ∏ m ∈ Finset.range k,
    segmentProduct r (nodes (Fin.last n)) 0 (y.val ⟨min m n,by omega⟩)

def commonColumnFactor {n : ℕ} (r : ℕ → A) (nodes : Fin (n+1) → A) (y : W (n+1)) : A :=
  ∏ j : Fin (n+1), columnFactor r nodes y j.val

/-- The weighted adjacent-column calculation before cancelling its common
column factor. It is an exact polynomial identity over any commutative ring. -/
theorem rawMatrix_weighted_recursion (r : ℕ → A) {n : ℕ}
    (nodes : Fin (n+1) → A) (y : W (n+1)) :
    commonColumnFactor r nodes y * (rawMatrix r nodes y).det =
      commonColumnFactor r nodes y *
        (segmentProduct r (nodes (Fin.last n)) 0 (y.val 0) *
          (∏ i : Fin n, (nodes (Fin.last n)-nodes i.castSucc)) * (intervalMatrix r nodes y).det) := by
  let b := nodes (Fin.last n)
  let s : ℕ → A := fun k => segmentProduct r b 0 (y.val ⟨min k n,by omega⟩)
  let c : ℕ → A := columnFactor r nodes y
  let B := rawMatrix r nodes y
  let U : Matrix (Fin (n+1)) (Fin (n+1)) A := fun i j => c j.val * B i j
  let D : Matrix (Fin (n+1)) (Fin (n+1)) A := fun i j =>
    Fin.cases (B i 0) (fun k => c k.val * (s k.val * B i k.succ - s (k.val+1) * B i k.castSucc)) j
  have hs (j : Fin (n+1)) : s j.val = segmentProduct r b 0 (y.val j) := by
    dsimp [s]
    simp only [Nat.min_eq_left (Nat.le_of_lt_succ j.isLt)]
  have hc0 : c 0 = 1 := by simp [c,columnFactor]
  have hcs (k : ℕ) : c (k+1) = c k * s k := by
    simp only [c,columnFactor,Finset.prod_range_succ,s,b]
  have hdet : U.det = D.det := by
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun j => s (j.val+1))
    · intro i
      simp only [U,D,Fin.val_zero,hc0,one_mul,Fin.cases_zero]
    · intro i j
      simp only [U,D,Fin.cases_succ,Fin.val_succ,Fin.val_castSucc,hcs]
      ring
  have hU : U.det = commonColumnFactor r nodes y * B.det := by
    change (Matrix.of (fun i j : Fin (n+1) => c j.val * B i j)).det =
      (∏ j : Fin (n+1), c j.val) * B.det
    exact Matrix.det_mul_row (fun j : Fin (n+1) => c j.val) B
  have hlast0 : D (Fin.last n) 0 = s 0 := by
    simp only [D,Fin.cases_zero,B,rawMatrix]
    exact (hs 0).symm
  have hlast (j : Fin n) : D (Fin.last n) j.succ = 0 := by
    change c j.val * (s j.val * segmentProduct r b 0 (y.val j.succ) -
      s (j.val+1) * segmentProduct r b 0 (y.val j.castSucc)) = 0
    rw [← hs j.succ,← hs j.castSucc]
    simp only [Fin.val_succ,Fin.val_castSucc]
    ring
  have hminor : D.submatrix (Fin.last n).succAbove (0 : Fin (n+1)).succAbove =
      (fun i j : Fin n => (nodes i.castSucc-b) * (c (j.val+1) * intervalMatrix r nodes y i j)) := by
    ext i j
    simp only [Matrix.submatrix_apply,Fin.succAbove_last,Fin.succAbove_zero,D,Fin.cases_succ]
    have hadj := segmentProduct_adjacent_difference r (nodes i.castSucc) b
      (y.property (Fin.castSucc_lt_succ (i := j))).le
    change c j.val * (s j.val * segmentProduct r (nodes i.castSucc) 0 (y.val j.succ) -
      s (j.val+1) * segmentProduct r (nodes i.castSucc) 0 (y.val j.castSucc)) = _
    have hs0 := hs j.castSucc
    have hs1 := hs j.succ
    simp only [Fin.val_castSucc,Fin.val_succ] at hs0 hs1
    rw [hs0,hs1,hadj,hcs,hs0]
    dsimp [intervalMatrix,b]
    ring
  have hminorDet : (D.submatrix (Fin.last n).succAbove (0 : Fin (n+1)).succAbove).det =
      (∏ i : Fin n, (nodes i.castSucc-b)) * (∏ j : Fin n, c (j.val+1)) *
        (intervalMatrix r nodes y).det := by
    rw [hminor]
    exact (Matrix.det_mul_column (fun i : Fin n => nodes i.castSucc-b)
      (Matrix.of (fun i j : Fin n => c (j.val+1) * intervalMatrix r nodes y i j))).trans (by
        rw [Matrix.det_mul_row (fun j : Fin n => c (j.val+1)) (intervalMatrix r nodes y)]
        ring)
  have hcommon : commonColumnFactor r nodes y = ∏ j : Fin n, c (j.val+1) := by
    unfold commonColumnFactor
    change (∏ j : Fin (n+1), c j.val) = _
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero,hc0,Fin.val_succ,one_mul]
  have hsign : (-1 : A)^n * (∏ i : Fin n, (nodes i.castSucc-b)) =
      ∏ i : Fin n, (b-nodes i.castSucc) := by
    calc
      _ = ∏ i : Fin n, -(nodes i.castSucc-b) := by
        rw [Finset.prod_neg,Finset.card_univ,Fintype.card_fin]
      _ = _ := Finset.prod_congr rfl (fun i _ => by ring)
  have hD : D.det = commonColumnFactor r nodes y *
      (s 0 * (∏ i : Fin n, (b-nodes i.castSucc)) * (intervalMatrix r nodes y).det) := by
    rw [Matrix.det_succ_row D (Fin.last n),Finset.sum_eq_single (0 : Fin (n+1))]
    · simp only [Fin.val_last,Fin.val_zero,add_zero,hlast0,hminorDet]
      calc
        _ = commonColumnFactor r nodes y * s 0 *
            ((-1 : A)^n * (∏ i : Fin n, (nodes i.castSucc-b))) * (intervalMatrix r nodes y).det := by
          rw [hcommon]
          ring
        _ = _ := by rw [hsign]; ring
    · intro j _ hj
      revert hj
      refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) j
      rw [hlast]
      ring
    · simp
  have hs0 : s 0 = segmentProduct r b 0 (y.val 0) := by
    simpa only [Fin.val_zero] using hs (0 : Fin (n+1))
  rw [hU,hD,hs0] at hdet
  exact hdet

theorem commonColumnFactor_ne_zero [IsDomain A] (r : ℕ → A) {n : ℕ}
    (nodes : Fin (n+1) → A) (y : W (n+1))
    (hP : ∀ j, segmentProduct r (nodes (Fin.last n)) 0 (y.val j) ≠ 0) :
    commonColumnFactor r nodes y ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  apply Finset.prod_ne_zero_iff.mpr
  intro m _
  exact hP ⟨min m n,by omega⟩

/-- The source raw alternant recursion over an integral domain. The nodes
may coincide; the formula has no Vandermonde denominator. -/
theorem rawMatrix_recursion [IsDomain A] (r : ℕ → A) {n : ℕ}
    (nodes : Fin (n+1) → A) (y : W (n+1))
    (hP : ∀ j, segmentProduct r (nodes (Fin.last n)) 0 (y.val j) ≠ 0) :
    (rawMatrix r nodes y).det =
      segmentProduct r (nodes (Fin.last n)) 0 (y.val 0) *
        (∏ i : Fin n, (nodes (Fin.last n)-nodes i.castSucc)) *
        ∑ x ∈ interlacingRows y,
          (∏ i : Fin n, r (x.val i) *
            segmentProduct r (nodes (Fin.last n)) (x.val i+1) (y.val i.succ)) *
          (rawMatrix r (fun i => nodes i.castSucc) x).det := by
  have h := rawMatrix_weighted_recursion r nodes y
  have hraw := mul_left_cancel₀ (commonColumnFactor_ne_zero r nodes y hP) h
  rw [intervalMatrix_det] at hraw
  exact hraw

end LevelAlternantBranching
end InhomogeneousModels
