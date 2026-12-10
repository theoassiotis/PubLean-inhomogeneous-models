module

public import DetStructures.KarlinMcGregor.Delta
public import Mathlib.Data.Fin.Tuple.Sort

                                                                                        
                                                                           
                                                              

/-! Finite Cauchy--Binet, indexed by strictly increasing intermediate tuples. -/
@[expose] public section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

open scoped BigOperators
namespace DetStructures.KM.FiniteCauchyBinet

abbrev Increasing (N M : ℕ) := {f : Fin N → Fin M // StrictMono f}
abbrev InjectiveTuple (N M : ℕ) := {f : Fin N → Fin M // Function.Injective f}

/-- An injective tuple is uniquely an increasing tuple followed by a permutation. -/
def permuteIncreasing {N M : ℕ} (p : Increasing N M × Equiv.Perm (Fin N)) :
    InjectiveTuple N M := ⟨p.1.val ∘ p.2, p.1.property.injective.comp p.2.injective⟩

theorem permuteIncreasing_bijective (N M : ℕ) :
    Function.Bijective (@permuteIncreasing N M) := by
  constructor
  · rintro ⟨g, σ⟩ ⟨h, τ⟩ heq
    have heq : g.val ∘ σ = h.val ∘ τ := congrArg Subtype.val heq
    have hg : (g.val ∘ σ) ∘ σ.symm = g.val := by ext i; simp
    have hh : (g.val ∘ σ) ∘ τ.symm = h.val := by rw [heq]; ext i; simp
    have hm₁ : Monotone ((g.val ∘ σ) ∘ σ.symm) := hg.symm ▸ g.property.monotone
    have hm₂ : Monotone ((g.val ∘ σ) ∘ τ.symm) := hh.symm ▸ h.property.monotone
    have hgh : g.val = h.val := hg.symm.trans ((Tuple.unique_monotone hm₁ hm₂).trans hh)
    have hστ : σ = τ := by
      apply Equiv.ext
      intro i
      apply g.property.injective
      exact (congrFun heq i).trans (congrFun hgh (τ i)).symm
    exact Prod.ext (Subtype.ext hgh) hστ
  · intro f
    let σ := Tuple.sort f.val
    have hg : StrictMono (f.val ∘ σ) :=
      (Tuple.monotone_sort f.val).strictMono_of_injective (f.property.comp σ.injective)
    refine ⟨(⟨f.val ∘ σ, hg⟩, σ.symm), ?_⟩
    apply Subtype.ext
    funext i
    simp [permuteIncreasing]

/-- Splitting the finite sum over injective tuples into sorted tuples and permutations. -/
theorem sum_injective {N M : ℕ} (F : InjectiveTuple N M → ℝ) :
    (∑ f, F f) = ∑ g : Increasing N M, ∑ σ : Equiv.Perm (Fin N),
      F (permuteIncreasing (g, σ)) := by
  simpa only [Fintype.sum_prod_type] using
    (Fintype.sum_bijective permuteIncreasing (permuteIncreasing_bijective N M)
      (fun p => F (permuteIncreasing p)) F (fun _ => rfl)).symm

/-- Multilinear expansion of the rows of a rectangular matrix product. -/
theorem det_product_expand {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (B : Matrix (Fin M) (Fin N) ℝ) :
    (Matrix.of fun i j => ∑ k, A i k * B k j).det =
      ∑ f : Fin N → Fin M, (∏ i, A i (f i)) *
        (Matrix.of fun i j => B (f i) j).det := by
  let D := (Matrix.detRowAlternating : (Fin N → ℝ) [⋀^Fin N]→ₗ[ℝ] ℝ).toMultilinearMap
  have hrows : (Matrix.of fun i j => ∑ k, A i k * B k j) =
      (fun i => ∑ k, A i k • (fun j => B k j)) := by
    ext i j
    simp [Finset.sum_apply]
  rw [hrows]
  change D (fun i => ∑ k, A i k • (fun j => B k j)) = _
  rw [D.map_sum]
  apply Finset.sum_congr rfl
  intro f _
  exact D.map_smul_univ (fun i => A i (f i)) (fun i j => B (f i) j)

theorem det_rows_zero_of_not_injective {N M : ℕ}
    (B : Matrix (Fin M) (Fin N) ℝ) (f : Fin N → Fin M)
    (hf : ¬ Function.Injective f) : (Matrix.of fun i j => B (f i) j).det = 0 := by
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨i, j, hij, hne⟩ := hf
  apply Matrix.det_zero_of_row_eq hne
  funext k
  simp [hij]

/-- Finite Cauchy--Binet with no factorials or ordering conventions left implicit. -/
theorem determinant_comp {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (B : Matrix (Fin M) (Fin N) ℝ) :
    (Matrix.of fun i j => ∑ k, A i k * B k j).det =
      ∑ g : Increasing N M, (Matrix.of fun i j => A i (g.val j)).det *
        (Matrix.of fun i j => B (g.val i) j).det := by
  rw [det_product_expand]
  let F : (Fin N → Fin M) → ℝ := fun f =>
    (∏ i, A i (f i)) * (Matrix.of fun i j => B (f i) j).det
  have hfilter : (∑ f : InjectiveTuple N M, F f.val) = ∑ f, F f := by
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro f hf
      have hn : ¬ Function.Injective f := fun h => hf ⟨⟨f, h⟩, rfl⟩
      simp only [F, det_rows_zero_of_not_injective B f hn, mul_zero]
    · intro f
      rfl
  change (∑ f, F f) = _
  rw [← hfilter, sum_injective]
  apply Finset.sum_congr rfl
  intro g _
  have hperm (σ : Equiv.Perm (Fin N)) :
      (Matrix.of fun i j => B (g.val (σ i)) j).det =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (Matrix.of fun i j => B (g.val i) j).det := by
    change ((Matrix.of fun i j => B (g.val i) j).submatrix σ id).det = _
    exact Matrix.det_permute σ (Matrix.of fun i j => B (g.val i) j)
  have hdetA : (∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i, A i (g.val (σ i))) = (Matrix.of fun i j => A i (g.val j)).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  simp only [F, permuteIncreasing, Function.comp_apply, hperm]
  calc
    _ = (∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i, A i (g.val (σ i))) * (Matrix.of fun i j => B (g.val i) j).det := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ _
      ring
    _ = _ := by rw [hdetA]

end DetStructures.KM.FiniteCauchyBinet
