module

public import InhomogeneousModels.BlockToeplitzPolynomialReproduction
public import InhomogeneousModels.RowHistory
public import Mathlib.Algebra.Polynomial.Sequence

/-! Completeness of the two exact degree<N bases used in §13.2. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators Polynomial
namespace InhomogeneousModels.BlockToeplitzPolynomial

/-- A finite sequence of exact degrees spans precisely the bounded-degree space. -/
theorem finitePolynomial_span {N : ℕ} (P : Fin N → Polynomial ℂ)
    (hP : ∀ i, (P i).degree=(i.val : WithBot ℕ)) :
    Submodule.span ℂ (Set.range P)=Polynomial.degreeLT ℂ N := by
  let S : Polynomial.Sequence ℂ :=
    { elems' := fun k => if hk : k<N then P ⟨k,hk⟩ else Polynomial.X^k
      degree_eq' := by intro k; split_ifs with hk; exact hP ⟨k,hk⟩; simp }
  have hr : Set.range P=S '' Set.Iio N := by
    ext q
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.isLt,by simp [S,i.isLt]⟩
    · rintro ⟨k,hk,rfl⟩
      change k<N at hk
      exact ⟨⟨k,hk⟩,by simp [S,hk]⟩
  rw [hr]
  apply S.span_degreeLT
  intro i _
  exact isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (S.ne_zero i))

theorem ratePolynomial_degree (a : Rates) (k : ℕ) :
    (ratePolynomial a k).degree=(k : WithBot ℕ) := by
  apply Polynomial.degree_eq_of_le_of_coeff_ne_zero
  · exact Polynomial.degree_le_of_natDegree_le (ratePolynomial_natDegree_le a k)
  · rw [ratePolynomial_top_coeff]
    exact Finset.prod_ne_zero_iff.mpr (fun r _ => neg_ne_zero.mpr (inv_ne_zero (a.atSite_ne_zero r)))

theorem ratePolynomial_span (a : Rates) (N : ℕ) :
    Submodule.span ℂ (Set.range (fun k : Fin N => ratePolynomial a k.val))=Polynomial.degreeLT ℂ N :=
  finitePolynomial_span _ (fun k => ratePolynomial_degree a k.val)

/-- The exact dual polynomial has the reverse degree N−1−k. -/
theorem dualPolynomial_degree (a : Rates) (M N : ℕ) {k : ℕ} (hk : k<N) :
    (dualPolynomial a M N k).degree=((N-1-k : ℕ) : WithBot ℕ) := by
  have hlinear (r : ℕ) : (1+Polynomial.C (-(a.atSite r : ℂ)⁻¹)*Polynomial.X).natDegree=1 := by
    rw [Polynomial.natDegree_one_add,Polynomial.natDegree_C_mul (neg_ne_zero.mpr (inv_ne_zero (a.atSite_ne_zero r)))]
    simp
  have hlnz (r : ℕ) : (1+Polynomial.C (-(a.atSite r : ℂ)⁻¹)*Polynomial.X)≠0 := by
    intro h
    have := hlinear r
    rw [h] at this
    simp at this
  have hnz : dualPolynomial a M N k≠0 := by
    unfold dualPolynomial
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero (a.atSite_ne_zero (M+k)))))
      (Finset.prod_ne_zero_iff.mpr (fun r _ => hlnz r))
  rw [Polynomial.degree_eq_natDegree hnz]
  congr 1
  unfold dualPolynomial
  rw [Polynomial.natDegree_C_mul (neg_ne_zero.mpr (inv_ne_zero (a.atSite_ne_zero (M+k)))),
    Polynomial.natDegree_prod _ _ (fun r _ => hlnz r)]
  simp only [hlinear,Finset.sum_const,Nat.card_Ico,smul_eq_mul,mul_one]
  omega

theorem dualPolynomial_span (a : Rates) (M N : ℕ) :
    Submodule.span ℂ (Set.range (fun k : Fin N => dualPolynomial a M N k.val))=Polynomial.degreeLT ℂ N := by
  have hr : Set.range (fun k : Fin N => dualPolynomial a M N k.val)=
      Set.range (fun k : Fin N => dualPolynomial a M N (Fin.rev k).val) := by
    exact (Fin.rev_surjective.range_comp _).symm
  rw [hr]
  apply finitePolynomial_span
  intro k
  rw [dualPolynomial_degree a M N (Fin.rev k).isLt]
  congr 1
  simp only [Fin.val_rev]
  omega

/-- Scalar coefficient completeness in the source left basis. -/
theorem exists_left_coefficients (a : Rates) (N : ℕ) (S : Polynomial ℂ)
    (hS : S.degree<(N : WithBot ℕ)) :
    ∃ c : Fin N → ℂ, ∀ z, S.eval z=∑ k, c k*p a k.val z := by
  have hm : S∈Submodule.span ℂ (Set.range (fun k : Fin N => ratePolynomial a k.val)) := by
    rw [ratePolynomial_span,Polynomial.mem_degreeLT]
    exact hS
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  refine ⟨c,fun z => ?_⟩
  have he := congrArg (fun q : Polynomial ℂ => q.eval z) hc
  simpa only [Polynomial.eval_finsetSum,Polynomial.eval_smul,smul_eq_mul,eval_ratePolynomial] using he.symm

/-- Scalar coefficient completeness in the exact dual basis. -/
theorem exists_dual_coefficients (a : Rates) (M N : ℕ) (S : Polynomial ℂ)
    (hS : S.degree<(N : WithBot ℕ)) :
    ∃ c : Fin N → ℂ, ∀ z, S.eval z=∑ k, c k*dual a M N k.val z := by
  have hm : S∈Submodule.span ℂ (Set.range (fun k : Fin N => dualPolynomial a M N k.val)) := by
    rw [dualPolynomial_span,Polynomial.mem_degreeLT]
    exact hS
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  refine ⟨c,fun z => ?_⟩
  have he := congrArg (fun q : Polynomial ℂ => q.eval z) hc
  simpa only [Polynomial.eval_finsetSum,Polynomial.eval_smul,smul_eq_mul,dual] using he.symm

/-- The exact flattening κ=kd+i, restricted to the finite degree window. -/
def blockCoordinateEquiv (d N : ℕ) [NeZero d] : Fin (d*N) ≃ Fin N × Fin d where
  toFun κ := (⟨(coordinate κ).1,coordinate_block_lt κ⟩,(coordinate κ).2)
  invFun q := ⟨q.1.val*d+q.2.val,by
    have h₁ : q.1.val*d+q.2.val<(q.1.val+1)*d := by nlinarith [q.2.isLt]
    have h₂ : (q.1.val+1)*d≤N*d := Nat.mul_le_mul_right d (by omega)
    simpa only [Nat.mul_comm d N] using h₁.trans_le h₂⟩
  left_inv κ := Fin.ext (coordinate_encode κ)
  right_inv q := by
    have h := (Nat.divModEquiv d).apply_symm_apply (q.1.val,q.2)
    refine Prod.ext ?_ ?_
    · apply Fin.ext
      change (q.1.val*d+q.2.val)/d=q.1.val
      exact congrArg Prod.fst h
    · change (Nat.divModEquiv d (q.1.val*d+q.2.val)).2=q.2
      exact congrArg Prod.snd h

theorem sum_coordinate {d N : ℕ} [NeZero d] (F : Fin N → Fin d → ℂ) :
    (∑ κ : Fin (d*N), F ⟨(coordinate κ).1,coordinate_block_lt κ⟩ (coordinate κ).2)=∑ k,∑ i,F k i := by
  exact ((blockCoordinateEquiv d N).sum_comp (fun q => F q.1 q.2)).trans (Fintype.sum_prod_type _)

/-- Entrywise evaluation of a matrix polynomial. -/
def evaluate {ι κ : Type*} (S : Matrix ι κ (Polynomial ℂ)) (z : ℂ) : Matrix ι κ ℂ :=
  Matrix.of (fun i j => (S i j).eval z)

/-- Every matrix polynomial of degree<N has the source left-stack form. -/
theorem exists_left_matrix {d : ℕ} [NeZero d] {ι : Type*} (a : Rates) (N : ℕ)
    (S : Matrix ι (Fin d) (Polynomial ℂ)) (hS : ∀ i j,(S i j).degree<(N : WithBot ℕ)) :
    ∃ A : Matrix ι (Fin (d*N)) ℂ, ∀ z,evaluate S z=A*leftBasis a N z := by
  choose c hc using fun i j => exists_left_coefficients a N (S i j) (hS i j)
  let A : Matrix ι (Fin (d*N)) ℂ := fun i κ => c i (coordinate κ).2 ⟨(coordinate κ).1,coordinate_block_lt κ⟩
  refine ⟨A,fun z => ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  change (S i j).eval z=∑ κ : Fin (d*N), c i (coordinate κ).2 ⟨(coordinate κ).1,coordinate_block_lt κ⟩ *
    (if (coordinate κ).2=j then p a (coordinate κ).1 z else 0)
  rw [sum_coordinate (fun k r => c i r k*(if r=j then p a k.val z else 0))]
  simpa using hc i j z

/-- Every transposed matrix polynomial of degree<N has the source right-stack form. -/
theorem exists_right_matrix {d : ℕ} [NeZero d] {ι : Type*} (a : Rates) (M N : ℕ)
    (S : Matrix ι (Fin d) (Polynomial ℂ)) (hS : ∀ i j,(S i j).degree<(N : WithBot ℕ)) :
    ∃ B : Matrix (Fin (d*N)) ι ℂ, ∀ z,(evaluate S z).transpose=rightBasis a M N z*B := by
  choose c hc using fun i j => exists_dual_coefficients a M N (S i j) (hS i j)
  let B : Matrix (Fin (d*N)) ι ℂ := fun κ i => c i (coordinate κ).2 ⟨(coordinate κ).1,coordinate_block_lt κ⟩
  refine ⟨B,fun z => ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  change (S j i).eval z=∑ κ : Fin (d*N), (if (coordinate κ).2=i then dual a M N (coordinate κ).1 z else 0)*
    c j (coordinate κ).2 ⟨(coordinate κ).1,coordinate_block_lt κ⟩
  rw [sum_coordinate (fun k r => (if r=i then dual a M N k.val z else 0)*c j r k)]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simpa only [mul_comm] using hc j i z

end InhomogeneousModels.BlockToeplitzPolynomial
