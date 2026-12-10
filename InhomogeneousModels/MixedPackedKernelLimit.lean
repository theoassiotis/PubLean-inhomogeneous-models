module

public import InhomogeneousModels.MixedPackedKernelAlgebra
public import InhomogeneousModels.MixedPackedKernelContour
public import InhomogeneousModels.MixedPackedTerminalBasis
public import InhomogeneousModels.PackedMixedSpectralIterated

@[expose] public section
open scoped BigOperators Topology NNReal
open Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace InhomogeneousModels.MixedPackedKernelAlgebra

/-- Integer-degree propagated terminal modes at each stored physical level. -/
def propagatedMode (a : Rates) (C : Contour) (α β : List ℝ) (t : ℝ) {N : ℕ}
    (p : FiniteArraySite (N+1)) (i : Fin (N+1)) : ℝ :=
  (packedMixedPsi a C α β t ((p.1.val : ℤ)-(i.val : ℤ)) p.2).re

theorem propagatedMode_hasSum {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (hα : ∀ b ∈ α, 0 ≤ b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (t : ℝ) {N : ℕ} (p : FiniteArraySite (N+1)) (i : Fin (N+1)) :
    HasSum (fun y => DetStructures.CV.spatialConvolution a.toDetEnvironment (N-p.1.val) p.2 y *
      terminal a C α β t N i y) (propagatedMode a C α β t p i) := by
  have h := packedMixedPsi_spatial_re_hasSum hCI hα hβ t i.rev.val (N-p.1.val) p.2
  have hd : (i.rev.val : ℤ)-((N-p.1.val : ℕ) : ℤ) = (p.1.val : ℤ)-(i.val : ℤ) := by
    have hi := i.isLt
    have hp := p.1.isLt
    simp only [Fin.val_rev]
    omega
  simpa only [hd,terminal,propagatedMode] using h

/-- Reindexing the sparse dual entrance by the source inner degree. -/
theorem finite_dual_sum {R : Type*} [CommRing R] (U : ℤ → R) (V : ℕ → R)
    {N : ℕ} (p q : Fin (N+1)) :
    (∑ i : Fin (N+1), U ((p.val : ℤ)-(i.val : ℤ)) *
      (if i ≤ q then V (q.val-i.val) else 0)) =
    ∑ j ∈ Finset.range (q.val+1), U ((p.val : ℤ)-(q.val : ℤ)+(j : ℤ)) * V j := by
  have he : (∑ i : Fin (N+1), U ((p.val : ℤ)-(i.val : ℤ)) *
      (if i ≤ q then V (q.val-i.val) else 0)) =
      ∑ i : Fin (N+1), if i ≤ q then U ((p.val : ℤ)-(i.val : ℤ)) * V (q.val-i.val) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ≤ q <;> simp only [hi,ite_true,ite_false,mul_zero]
  rw [he,← Finset.sum_filter]
  apply Finset.sum_bij (fun i _ => q.val-i.val)
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    have hq := q.isLt
    simp only [Finset.mem_range]
    change i.val ≤ q.val at h
    omega
  · intro i hi j hj hij
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    apply Fin.ext
    change i.val ≤ q.val at hi'
    change j.val ≤ q.val at hj'
    omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    let i : Fin (N+1) := ⟨q.val-j,by have := q.isLt; omega⟩
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · change q.val-j ≤ q.val
      omega
    · change q.val-(q.val-j) = j
      omega
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    have hd : (p.val : ℤ)-(i.val : ℤ) = (p.val : ℤ)-(q.val : ℤ)+((q.val-i.val : ℕ) : ℤ) := by
      change i.val ≤ q.val at hi'
      omega
    rw [hd]

/-- The generic real Gram/resolvent kernel reduces to the exact source
finite spectral sum before any contour manipulation. -/
theorem limitKernel_eq_spectral_re {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (hα : ∀ b ∈ α, 0 ≤ b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (t : ℝ) {N : ℕ} (p q : FiniteArraySite (N+1)) :
    VirtualArrayCorrelations.limitKernel a (gram a C α β t N) (propagatedMode a C α β t) p q =
      -VirtualArrayCorrelations.chronological a p q +
      ∑ j ∈ Finset.range (q.1.val+1),
        (packedMixedPsi a C α β t ((p.1.val : ℤ)-(q.1.val : ℤ)+(j : ℤ)) p.2).re *
          (packedMixedPhi a I α β t j q.2).re := by
  unfold VirtualArrayCorrelations.limitKernel
  rw [mixedGram_inv hCI hα hβ t N]
  congr 1
  have hs : (∑ i : Fin (N+1), ∑ j : Fin (N+1),
      propagatedMode a C α β t p i * realGauge (packedMixedInverseCoeff α β t) (N+1) i j *
        VirtualArrayCorrelations.entrance a j q) =
      ∑ i : Fin (N+1), propagatedMode a C α β t p i *
        (if i ≤ q.1 then (packedMixedPhi a I α β t (q.1.val-i.val) q.2).re else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_assoc,← Finset.mul_sum]
    rw [mixedRealGauge_entrance hCI t q.1 i q.2]
  rw [hs]
  exact finite_dual_sum (fun k => (packedMixedPsi a C α β t k p.2).re)
    (fun k => (packedMixedPhi a I α β t k q.2).re) p.1 q.1

/-- All integer Ψ modes are real, including the propagated negative ones. -/
theorem packedMixedPsi_int_ofReal_re {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (hα : ∀ b ∈ α, 0 ≤ b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (t : ℝ≥0) (j : ℤ) (x : ℕ) :
    ((packedMixedPsi a C α β t j x).re : ℂ) = packedMixedPsi a C α β t j x := by
  cases j with
  | ofNat j => exact (packedMixedPsi_nat_real hCI hα hβ t j x).symm
  | negSucc j =>
    have h := packedMixedPsi_neg_ofReal_re hCI hα hβ (t : ℝ)
      (fun y => (packedMixedPsi_nat_real hCI hα hβ t 0 y).symm) (j+1) x
    convert h using 1 <;> congr 2 <;> omega

/-- Convert a zero-based finite stored level to the literal source level. -/
def sourceSite {N : ℕ} (p : FiniteArraySite (N+1)) : ArraySite :=
  (⟨p.1.val+1,by omega⟩,p.2)

/-- The actual limiting kernel is the literal corrected equation (10),
with no transpose, gauge, or model-specific input left over. -/
theorem limitKernel_eq_packedKernel {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (hα : ∀ b ∈ α, 0 ≤ b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (t : ℝ≥0) {N : ℕ} (p q : FiniteArraySite (N+1)) :
    (VirtualArrayCorrelations.limitKernel a (gram a C α β t N) (propagatedMode a C α β t) p q : ℂ) =
      packedKernel a C I (packedSymbol α β t) (sourceSite p) (sourceSite q) := by
  rw [limitKernel_eq_spectral_re hCI hα hβ,packedKernel_eq_spectralKernel hCI]
  simp only [spectralKernel,sourceSite,VirtualArrayCorrelations.chronological,
    Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_sum,Complex.ofReal_mul,
    packedMixedPsi_int_ofReal_re hCI hα hβ t,packedMixedPhi_ofReal_re hCI]
  congr 1
  · have hlt : p.1.val+1 < q.1.val+1 ↔ p.1.val < q.1.val := by omega
    simp only [hlt,Nat.add_sub_add_right]
    split_ifs <;> rfl
  · apply Finset.sum_congr rfl
    intro j _
    congr 2
    omega

end InhomogeneousModels.MixedPackedKernelAlgebra
