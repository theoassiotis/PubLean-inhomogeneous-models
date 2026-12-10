module

public import InhomogeneousModels.EdgeLinkInverseSupport

/-! The permutation-support part of Proposition9.4 (source pp77–78).
After scalar cancellation, every nonidentity permutation has a crossing
whose two nonzero factors would violate the strict/weak chamber ordering. -/
@[expose] public section
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
namespace InhomogeneousModels
namespace EdgeLinkInverse

/-- A nonidentity permutation has the crossing used in the source proof.
Choose its first moved column j and i=σ⁻¹(j). This also gives σ(i)=j. -/
theorem permutation_crossing {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
    ∃ j i : Fin n, j < i ∧ j < σ j ∧ σ i = j := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i => σ i ≠ i)
  have hS : S.Nonempty := by
    by_contra hn
    apply hσ
    apply Equiv.ext
    intro i
    by_contra hi
    exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  let j := S.min' hS
  have hj : σ j ≠ j := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hfixed (k : Fin n) (hk : k < j) : σ k = k := by
    by_contra hn
    have hmin := Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k,hn⟩)
    exact (not_lt_of_ge hmin) hk
  have hjlt : j < σ j := by
    have hjle : j ≤ σ j := by
      by_contra hn
      have hfix := hfixed (σ j) (lt_of_not_ge hn)
      exact hj (σ.injective hfix)
    exact lt_of_le_of_ne hjle (Ne.symm hj)
  let i := σ.symm j
  have he : σ i = j := σ.apply_symm_apply j
  have hinlt : ¬i < j := by
    intro hi
    have hfix := hfixed i hi
    exact hi.ne (hfix.symm.trans he)
  have hine : i ≠ j := by
    intro hij
    exact hj (hij ▸ he)
  exact ⟨j,i,lt_of_le_of_ne (le_of_not_gt hinlt) (Ne.symm hine),hjlt,he⟩

/-- Strict integer tuples gain at least the index difference between sites. -/
theorem strictMono_gap {n : ℕ} (x : Fin n → ℕ) (hx : StrictMono x)
    (i j : Fin n) (hij : i ≤ j) : x i + (j.val-i.val) ≤ x j := by
  have hgap : ∀ k (hk : k<n), i.val ≤ k → x i+(k-i.val) ≤ x ⟨k,hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk hi
      have he : i = ⟨0,hk⟩ := Fin.ext (by change i.val = 0; omega)
      rw [he]
      simp
    | succ k ih =>
      intro hk hi
      by_cases heq : i.val = k+1
      · have he : i = ⟨k+1,hk⟩ := Fin.ext heq
        rw [he]
        simp
      · have hk' : k<n := by omega
        have hprev := ih hk' (by omega)
        have hinc := hx (show (⟨k,hk'⟩ : Fin n) < ⟨k+1,hk⟩ from Nat.lt_succ_self k)
        omega
  exact hgap j.val j.isLt hij

def rightMatrix (a : Rates) {N : ℕ} (x y : W (N+1)) : Matrix (Fin (N+1)) (Fin (N+1)) ℂ :=
  fun i j => compose (kernelPower (psiRightInv a) (N-i.val))
    (kernelPower (psiRight a) (N-j.val)) (x.val i) (y.val j)

def leftMatrix (a : Rates) {N : ℕ} (x y : WeakW (N+1)) : Matrix (Fin (N+1)) (Fin (N+1)) ℂ :=
  fun i j => compose (kernelPower (psiLeftInv a) i.val)
    (kernelPower (psiLeft a) j.val) (x.val i) (y.val j)

theorem rightMatrix_diag (a : Rates) {N : ℕ} (x y : W (N+1)) (i : Fin (N+1)) :
    rightMatrix a x y i i = delta (x.val i) (y.val i) := by
  simp [rightMatrix,right_power_contraction,kernelPower]

theorem leftMatrix_diag (a : Rates) {N : ℕ} (x y : WeakW (N+1)) (i : Fin (N+1)) :
    leftMatrix a x y i i = delta (x.val i) (y.val i) := by
  simp [leftMatrix,left_power_contraction,kernelPower]

theorem rightMatrix_below_support (a : Rates) {N : ℕ} (x y : W (N+1))
    (i j : Fin (N+1)) (hji : j < i) (hn : rightMatrix a x y i j ≠ 0) : x.val i ≤ y.val j := by
  have hp : N-i.val ≤ N-j.val := by have := i.isLt; have := j.isLt; omega
  simp only [rightMatrix,right_power_contraction,ite_eq_left hp] at hn
  by_contra hxy
  exact hn (rightPower_zero_of_lt a _ _ _ (lt_of_not_ge hxy))

theorem rightMatrix_above_support (a : Rates) {N : ℕ} (x y : W (N+1))
    (i j : Fin (N+1)) (hij : i < j) (hn : rightMatrix a x y i j ≠ 0) :
    y.val j ≤ x.val i+(j.val-i.val) := by
  have hp : ¬ (N-i.val ≤ N-j.val) := by have := i.isLt; have := j.isLt; omega
  have he : (N-i.val)-(N-j.val) = j.val-i.val := by have := i.isLt; have := j.isLt; omega
  simp only [rightMatrix,right_power_contraction,ite_eq_right hp,he] at hn
  by_contra hxy
  exact hn (rightInvPower_zero_of_large a _ _ _ (lt_of_not_ge hxy))

theorem leftMatrix_above_support (a : Rates) {N : ℕ} (x y : WeakW (N+1))
    (i j : Fin (N+1)) (hij : i < j) (hn : leftMatrix a x y i j ≠ 0) : y.val j < x.val i := by
  have hp : i.val ≤ j.val := hij.le
  simp only [leftMatrix,left_power_contraction,ite_eq_left hp] at hn
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show j.val-i.val ≠ 0 by omega)
  rw [hk] at hn
  by_contra hxy
  exact hn (leftPower_succ_zero_of_le a k _ _ (le_of_not_gt hxy))

theorem leftMatrix_below_support (a : Rates) {N : ℕ} (x y : WeakW (N+1))
    (i j : Fin (N+1)) (hji : j < i) (hn : leftMatrix a x y i j ≠ 0) : x.val i ≤ y.val j := by
  have hp : ¬ (i.val ≤ j.val) := by omega
  simp only [leftMatrix,left_power_contraction,ite_eq_right hp] at hn
  by_contra hxy
  exact hn (leftInvPower_zero_of_lt a _ _ _ (lt_of_not_ge hxy))

private theorem det_eq_diagonal_of_permutation_support {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hperm : ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 → (∏ i, A i (σ i)) = 0) :
    A.det = ∏ i, A i i := by
  rw [← Matrix.det_transpose,Matrix.det_apply']
  simp only [Matrix.transpose_apply]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    rw [hperm σ hσ,mul_zero]
  · simp

private theorem prod_delta_tuple {n : ℕ} (x y : Fin n → ℕ) :
    (∏ i, (delta (x i) (y i) : ℂ)) = delta x y := by
  by_cases hxy : x=y
  · subst y
    simp [delta]
  · have hne : ∃ i, x i ≠ y i := by
      by_contra hn
      push Not at hn
      exact hxy (funext hn)
    obtain ⟨i,hi⟩ := hne
    rw [delta,ite_eq_right hxy]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [delta,hi])

/-- Proposition9.4's right determinant. The crossing factors are incompatible
with strict integer gaps and inverse support (110), exactly as in the source. -/
theorem rightMatrix_det (a : Rates) {N : ℕ} (x y : W (N+1)) :
    (rightMatrix a x y).det = delta x y := by
  rw [det_eq_diagonal_of_permutation_support]
  · simp only [rightMatrix_diag]
    simpa only [delta,Subtype.val_inj] using prod_delta_tuple x.val y.val
  · intro σ hσ
    by_contra hp
    have hn (i) : rightMatrix a x y i (σ i) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i)
    obtain ⟨j,i,hji,hjs,hsig⟩ := permutation_crossing σ hσ
    have hi : x.val i ≤ y.val j := by
      simpa only [hsig] using rightMatrix_below_support a x y i (σ i) (hsig ▸ hji) (hn i)
    have hj := rightMatrix_above_support a x y j (σ j) hjs (hn j)
    have hx := x.property hji
    have hy := strictMono_gap y.val y.property j (σ j) hjs.le
    omega

/-- Proposition9.4's weak-left determinant. The strict forward-left support
and the lower support of inverse differences rule out every crossing. -/
theorem leftMatrix_det (a : Rates) {N : ℕ} (x y : WeakW (N+1)) :
    (leftMatrix a x y).det = delta x y := by
  rw [det_eq_diagonal_of_permutation_support]
  · simp only [leftMatrix_diag]
    simpa only [delta,Subtype.val_inj] using prod_delta_tuple x.val y.val
  · intro σ hσ
    by_contra hp
    have hn (i) : leftMatrix a x y i (σ i) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i)
    obtain ⟨j,i,hji,hjs,hsig⟩ := permutation_crossing σ hσ
    have hi : x.val i ≤ y.val j := by
      simpa only [hsig] using leftMatrix_below_support a x y i (σ i) (hsig ▸ hji) (hn i)
    have hj := leftMatrix_above_support a x y j (σ j) hjs (hn j)
    have hx := x.property hji.le
    have hy := y.property hjs.le
    omega

end EdgeLinkInverse
end InhomogeneousModels
