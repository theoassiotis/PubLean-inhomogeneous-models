module
public import DetStructures.VirtualBasisGauge
public import DetStructures.KernelAssembly

/-! Exact finite all-level cancellation of the actual triangular Gram gauge. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.CountableEnsemble

theorem sum_fin_truncated {N n : ℕ} (hn : n ≤ N) (f : ℕ → ℂ) :
    (∑ i : Fin N, if i.val < n then f i.val else 0) = ∑ i ∈ Finset.range n, f i := by
  calc
    _ = ∑ i ∈ Finset.range N, if i < n then f i else 0 :=
      Fin.sum_univ_eq_sum_range (fun i => if i < n then f i else 0) N
    _ = _ := by
      rw [← Finset.sum_subset (Finset.range_mono hn)]
      · apply Finset.sum_congr rfl
        intro i hi
        exact ite_eq_left (Finset.mem_range.mp hi)
      · intro i _ hi
        exact ite_eq_right (by simpa only [Finset.mem_range] using hi)

theorem virtualGauge_dual_sum (E : Environment) (t R r : ℝ) (hr : 0 < r)
    (N n₁ n₂ x₁ x₂ : ℕ) (hn₂ : n₂ ≤ N) :
    (∑ i : Fin N, ∑ j : Fin N,
      KA.PsiZ E t R ((n₁ : ℤ) - 1 - (i.val : ℤ)) x₁ * VBG.T N (t : ℂ) i j *
        (if j.val < n₂ then (CV.virtualConvolution E (n₂ - 1 - j.val) x₂ : ℂ) else 0)) =
      ∑ k ∈ Finset.range n₂,
        KA.PsiZ E t R ((n₁ : ℤ) - ((k + 1 : ℕ) : ℤ)) x₁ * BO.Phi E t r (n₂ - 1 - k) x₂ := by
  calc
    _ = ∑ i : Fin N, KA.PsiZ E t R ((n₁ : ℤ) - 1 - (i.val : ℤ)) x₁ *
        (∑ j : Fin N, VBG.T N (t : ℂ) i j *
          (if j.val < n₂ then (CV.virtualConvolution E (n₂ - 1 - j.val) x₂ : ℂ) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i : Fin N, if i.val < n₂ then
        KA.PsiZ E t R ((n₁ : ℤ) - ((i.val + 1 : ℕ) : ℤ)) x₁ *
          BO.Phi E t r (n₂ - 1 - i.val) x₂ else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [VBG.T_virtual_eq_Phi E t r hr hn₂]
      have he : (n₁ : ℤ) - 1 - (i.val : ℤ) = (n₁ : ℤ) - ((i.val + 1 : ℕ) : ℤ) := by omega
      rw [he]
      split_ifs <;> simp
    _ = _ := sum_fin_truncated hn₂ (fun k =>
      KA.PsiZ E t R ((n₁ : ℤ) - ((k + 1 : ℕ) : ℤ)) x₁ * BO.Phi E t r (n₂ - 1 - k) x₂)

end DetStructures.CountableEnsemble
