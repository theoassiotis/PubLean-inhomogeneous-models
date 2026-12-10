module

public import InhomogeneousModels.BridgeScalarProbabilitySourceAnalytic
public import InhomogeneousModels.BridgeRHPTransformInfinity
public import InhomogeneousModels.BlockToeplitzRHPDeterminant
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Reindex the scalar finite Riemann--Hilbert solution by Fin 2 and
normalize it after the change of variables z ↦ 1-z. -/
@[expose] public section

noncomputable section

open Set Filter Bornology Metric
open scoped Topology Matrix.Norms.Operator

attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.BridgeScalar

open BlockToeplitz BlockToeplitzBridge BlockToeplitzRHP BridgeRHP

/-- Scalar blocks are indexed in their printed order, upper-left first. -/
def scalarBlockEquiv : BlockIndices 1 ≃ Fin 2 := finSumFinEquiv

def scalarBlockMatrix : BlockMatrix 1 ≃ₐ[ℂ] ScalarMatrix :=
  Matrix.reindexAlgEquiv ℂ ℂ scalarBlockEquiv

@[simp] theorem scalarBlockEquiv_symm_zero : scalarBlockEquiv.symm 0 = Sum.inl 0 := by
  apply scalarBlockEquiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

@[simp] theorem scalarBlockEquiv_symm_one : scalarBlockEquiv.symm 1 = Sum.inr 0 := by
  apply scalarBlockEquiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

@[simp] theorem scalarBlockMatrix_apply (A : BlockMatrix 1) (i j : Fin 2) :
    scalarBlockMatrix A i j = A (scalarBlockEquiv.symm i) (scalarBlockEquiv.symm j) := rfl

@[simp] theorem scalarBlockMatrix_fromBlocks (A B C D : Matrix (Fin 1) (Fin 1) ℂ) :
    scalarBlockMatrix (Matrix.fromBlocks A B C D) = mat2 (A 0 0) (B 0 0) (C 0 0) (D 0 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp] theorem scalarBlockMatrix_inv (A : BlockMatrix 1) :
    scalarBlockMatrix A⁻¹ = (scalarBlockMatrix A)⁻¹ :=
  (Matrix.inv_submatrix_equiv A scalarBlockEquiv.symm scalarBlockEquiv.symm).symm

@[simp] theorem scalarBlockMatrix_inverseNormalization (N : ℕ) (z : ℂ) :
    scalarBlockMatrix (inverseNormalization 1 N z) = infinityNormalization N z := by
  simp [inverseNormalization, infinityNormalization]

private theorem tendsto_mat2 {ι : Type*} {l : Filter ι} {a b c d : ι → ℂ} {A B C D : ℂ}
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) (hc : Tendsto c l (𝓝 C))
    (hd : Tendsto d l (𝓝 D)) :
    Tendsto (fun z => mat2 (a z) (b z) (c z) (d z)) l (𝓝 (mat2 A B C D)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

/-- Finite-dimensional limit from the entrywise big-O normalization. -/
theorem scalar_normalization_tendsto {N : ℕ} {Y : ℂ → BlockMatrix 1}
    (hY : NormalizedAtInfinity N Y) :
    Tendsto (fun z => scalarBlockMatrix (Y z) * infinityNormalization N z)
      (cobounded ℂ) (𝓝 1) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have ht := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hY.tendsto
      (scalarBlockEquiv.symm i)) (scalarBlockEquiv.symm j))
  simpa only [← scalarBlockMatrix_apply, map_mul, scalarBlockMatrix_inverseNormalization, map_one] using ht

/-- The factor (-1)^N restores the leading diagonal after z ↦ 1-z. -/
private theorem normalization_shift {N : ℕ} {Y : ℂ → BlockMatrix 1}
    (hY : Tendsto (fun z => scalarBlockMatrix (Y z) * infinityNormalization N z)
      (cobounded ℂ) (𝓝 1)) :
    Tendsto (fun z => ((-1 : ℂ)^N • scalarBlockMatrix (Y (1-z))) * infinityNormalization N z)
      (cobounded ℂ) (𝓝 1) := by
  let s : ℂ := (-1 : ℂ)^N
  let u (z : ℂ) := (1-z)/z
  have hshift : Tendsto (fun z : ℂ => 1-z) (cobounded ℂ) (cobounded ℂ) :=
    tendsto_const_sub_cobounded (1:ℂ)
  have hu : Tendsto u (cobounded ℂ) (𝓝 (-1)) := by
    have hinv : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
    have ht := hinv.sub_const 1
    rw [zero_sub] at ht
    apply ht.congr'
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
    dsimp only [u]
    field_simp
  have hpow : Tendsto (fun z => u z ^ N) (cobounded ℂ) (𝓝 s) := hu.pow N
  have hs : s≠0 := pow_ne_zero _ (by norm_num)
  have hD := (tendsto_const_nhds (x := s)).smul
    (tendsto_mat2 hpow (tendsto_const_nhds (x := (0:ℂ)))
      (tendsto_const_nhds (x := (0:ℂ))) (hpow.inv₀ hs))
  have hss : s*s = 1 := by
    dsimp only [s]
    rw [←mul_pow,neg_mul_neg,one_mul,one_pow]
  have hD1 : s • mat2 s 0 0 s⁻¹ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply,smul_eq_mul,hss,hs]
  rw [hD1] at hD
  have ht := (hY.comp hshift).mul hD
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_ne_cobounded (0 : ℂ),eventually_ne_cobounded (1 : ℂ)] with z hz0 hz1
  have h1z : (1:ℂ)-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  change scalarBlockMatrix (Y (1-z))*infinityNormalization N (1-z)*
      (s • mat2 (u z^N) 0 0 (u z^N)⁻¹) =
    (s • scalarBlockMatrix (Y (1-z))) * infinityNormalization N z
  have he : infinityNormalization N (1-z)*mat2 (u z^N) 0 0 (u z^N)⁻¹ =
      infinityNormalization N z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [infinityNormalization,Matrix.mul_apply,Fin.sum_univ_two,u,div_pow]
      <;> field_simp [pow_ne_zero N hz0,pow_ne_zero N h1z]
  rw [Matrix.mul_smul, mul_assoc, he, Matrix.smul_mul]

/-- The scalar inside continuation with the canonical shifted normalization. -/
def shiftedInside (a : Rates) (f : ℕ → Symbol 1) (N M m : ℕ) (z : ℂ) : ScalarMatrix :=
  (-1 : ℂ)^N • scalarBlockMatrix (insideMatrix a sourceContour f N M m (1-z))

/-- The scalar outside continuation with the canonical shifted normalization. -/
def shiftedOutside (a : Rates) (f : ℕ → Symbol 1) (N M m : ℕ) (z : ℂ) : ScalarMatrix :=
  (-1 : ℂ)^N • scalarBlockMatrix (outsideMatrix a sourceContour f N M m (1-z))

/-- The actual shifted outside continuation tends to the normalized identity. -/
theorem shiftedOutside_normalized {a : Rates} {R : ℝ} (hC : RateContour a R sourceContour)
    {f : ℕ → Symbol 1} (N M m : ℕ) (hN : 0<N)
    (hf : HolomorphicPrefix R f (m+1)) (hG : (gram a sourceContour f N M m).det≠0) :
    Tendsto (fun z => shiftedOutside a f N M m z * infinityNormalization N z)
      (cobounded ℂ) (𝓝 1) := by
  unfold shiftedOutside
  apply normalization_shift
  apply (scalar_normalization_tendsto (solutionMatrix_normalized hC N M m hN hf hG)).congr'
  have hc := (tendsto_const_sub_cobounded (1:ℂ)).eventually (eventually_cobounded_le_norm (E := ℂ) 2)
  filter_upwards [hc] with z hz
  have hz' : z ∈ (closedBall (1:ℂ) 1)ᶜ := by
    have h : 1 < ‖z-(1:ℂ)‖ := (by norm_num : (1:ℝ)<2).trans_le (by simpa [norm_sub_rev] using hz)
    simpa [mem_compl_iff,mem_closedBall,dist_eq_norm] using h
  rw [show solutionMatrix a sourceContour f N M m z = outsideMatrix a sourceContour f N M m z from
    solutionMatrix_eq_outside zero_lt_one hC N M m hf hz']

end InhomogeneousModels.BridgeScalar
