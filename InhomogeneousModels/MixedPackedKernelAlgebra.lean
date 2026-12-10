module

public import InhomogeneousModels.VirtualArrayCorrelationsSummability
public import InhomogeneousModels.PackedMixedSpectralSpan
public import InhomogeneousModels.PackedMixedSpectralPropagation
public import InhomogeneousModels.PackedMixedSpectralReality
public import InhomogeneousModels.PackedContourDeformation
public import DetStructures.VirtualBasisGauge.Matrix

@[expose] public section
open scoped BigOperators Topology
open Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace InhomogeneousModels.MixedPackedKernelAlgebra

/-- Descending terminal degrees, exactly matching the source virtual-row
order. At depth N+1 the degree of column i is i.rev.val=N-i.val. -/
def terminal (a : Rates) (C : Contour) (α β : List ℝ) (t : ℝ) (N : ℕ)
    (i : Fin (N+1)) (x : ℕ) : ℝ :=
  (packedMixedPsi a C α β t (i.rev.val : ℤ) x).re

/-- General reciprocal-symbol upper unitriangular convolution matrix. -/
def gauge (e : ℕ → ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i ≤ j then e (j.val-i.val) else 0

theorem gauge_det (e : ℕ → ℂ) (he : e 0 = 1) (n : ℕ) : (gauge e n).det = 1 := by
  have hu : (gauge e n).IsUpperTriangular := fun i j hij => ite_eq_right (not_le_of_gt hij)
  rw [Matrix.det_of_isUpperTriangular hu]
  simp [gauge,he]

/-- The triangular coefficient conversion at every physical level, not only
at the top. This is the finite algebra behind source Lemma 7.8. -/
theorem gauge_virtual (e : ℕ → ℂ) (V : ℕ → ℕ → ℂ) {n : ℕ}
    (q i : Fin n) (x : ℕ) :
    (∑ j : Fin n, gauge e n i j * (if j ≤ q then V (q.val-j.val) x else 0)) =
      if i ≤ q then ∑ m ∈ Finset.range (q.val-i.val+1), e m * V ((q.val-i.val)-m) x else 0 := by
  by_cases hi : i ≤ q
  · rw [ite_eq_left hi]
    have hs : (∑ j : Fin n, gauge e n i j * (if j ≤ q then V (q.val-j.val) x else 0)) =
        ∑ j : Fin n, if i ≤ j ∧ j ≤ q then
          e (j.val-i.val) * V ((q.val-i.val)-(j.val-i.val)) x else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i ≤ j <;> by_cases hjq : j ≤ q
      · have hd : (q.val-i.val)-(j.val-i.val) = q.val-j.val := by
          change i.val ≤ j.val at hij
          omega
        simp [gauge,hij,hjq,hd]
      · simp [gauge,hij,hjq]
      · simp [gauge,hij]
      · simp [gauge,hij]
    rw [hs]
    exact DetStructures.VBG.sum_fin_interval i q hi (fun m => e m * V ((q.val-i.val)-m) x)
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ≤ q
    · have hij : ¬ i ≤ j := fun h => hi (h.trans hj)
      simp only [gauge,ite_eq_right hij,zero_mul]
    · simp only [ite_eq_right hj,mul_zero]

/-- Exact all-level virtual-to-inner-function conversion for the finite
mixed symbol, retaining the original Φ naming and coordinate order. -/
theorem mixedGauge_entrance {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (t : ℝ) {N : ℕ} (q i : Fin (N+1)) (x : ℕ) :
    (∑ j : Fin (N+1), gauge (packedMixedInverseCoeff α β t) (N+1) i j *
      (VirtualArrayCorrelations.entrance a j (q,x) : ℂ)) =
      if i ≤ q then packedMixedPhi a I α β t (q.val-i.val) x else 0 := by
  have h := gauge_virtual (packedMixedInverseCoeff α β t)
    (fun k x => (DetStructures.CV.virtualConvolution a.toDetEnvironment k x : ℂ)) q i x
  have he (j : Fin (N+1)) : (VirtualArrayCorrelations.entrance a j (q,x) : ℂ) =
      if j ≤ q then (DetStructures.CV.virtualConvolution a.toDetEnvironment (q.val-j.val) x : ℂ) else 0 := by
    unfold VirtualArrayCorrelations.entrance
    by_cases hj : j ≤ q
    · have hv : j.val ≤ q.val := hj
      rw [ite_eq_left hj,ite_eq_left hv]
    · have hv : ¬j.val ≤ q.val := hj
      rw [ite_eq_right hj,ite_eq_right hv]
      rfl
  simp only [he]
  simpa only [← packedMixedPhi_eq_virtual_convolution hCI] using h

/-- Source Lemma 7.8 and biorthogonality give genuine summability of every
virtual/terminal scalar pairing. No formal interchange is assumed. -/
theorem virtual_psi_summable {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (hα : ∀ b ∈ α, 0 ≤ b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (t : ℝ) (d j : ℕ) :
    Summable (fun x => (DetStructures.CV.virtualConvolution a.toDetEnvironment d x : ℂ) *
      packedMixedPsi a C α β t (j : ℤ) x) := by
  let S : Submodule ℂ (ℕ → ℂ) := {
    carrier := {f : ℕ → ℂ | Summable (fun x => f x * packedMixedPsi a C α β t (j : ℤ) x)}
    zero_mem' := by
      change Summable (fun x => (0 : ℕ → ℂ) x * packedMixedPsi a C α β t (j : ℤ) x)
      simp
    add_mem' := by
      intro f g hf hg
      change Summable (fun x => (f+g) x * packedMixedPsi a C α β t (j : ℤ) x)
      simpa only [Pi.add_apply,add_mul] using hf.add hg
    smul_mem' := by
      intro c f hf
      change Summable (fun x => (c • f) x * packedMixedPsi a C α β t (j : ℤ) x)
      simpa only [Pi.smul_apply,smul_eq_mul,mul_assoc] using hf.mul_left c }
  have hspan : Submodule.span ℂ ((fun k => packedMixedPhi a I α β t k) '' Set.Iio (d+1)) ≤ S := by
    apply Submodule.span_le.mpr
    rintro f ⟨k,hk,rfl⟩
    change Summable (fun x => packedMixedPhi a I α β t k x * packedMixedPsi a C α β t (j : ℤ) x)
    simpa only [mul_comm] using (packedMixed_biorthogonal_hasSum hCI hα hβ t j k).2.summable
  rw [packedMixedPhi_span_eq_virtual_span hCI t (d+1)] at hspan
  exact hspan (Submodule.subset_span ⟨d,Nat.lt_succ_self d,rfl⟩)

/-- The actual real top Gram matrix; existence of its entries follows from
checked span and biorthogonality, rather than a conditional pairing input. -/
def gram (a : Rates) (C : Contour) (α β : List ℝ) (t : ℝ) (N : ℕ) :
    Matrix (Fin (N+1)) (Fin (N+1)) ℝ := fun i j =>
  ∑' x, DetStructures.CV.virtualConvolution a.toDetEnvironment i.rev.val x * terminal a C α β t N j x

theorem gram_hasSum {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (hα : ∀ b ∈ α, 0 ≤ b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (t : ℝ) (N : ℕ) (i j : Fin (N+1)) :
    HasSum (fun x => DetStructures.CV.virtualConvolution a.toDetEnvironment i.rev.val x *
      terminal a C α β t N j x) (gram a C α β t N i j) := by
  have hs := (virtual_psi_summable hCI hα hβ t i.rev.val j.rev.val).hasSum
  have hr := Complex.reCLM.hasSum hs
  have hsr : Summable (fun x => DetStructures.CV.virtualConvolution a.toDetEnvironment i.rev.val x *
      terminal a C α β t N j x) := by
    simpa only [Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,terminal] using hr.summable
  exact hsr.hasSum

/-- Real coefficient matrix of the actual inner convolution. No assumption
on coefficient realness is needed, because the virtual functions are real. -/
def realGauge (e : ℕ → ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (gauge e n i j).re

theorem realGauge_det (e : ℕ → ℂ) (he : e 0 = 1) (n : ℕ) : (realGauge e n).det = 1 := by
  have hu : (realGauge e n).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    rw [realGauge,gauge,ite_eq_right (not_le_of_gt hij)]
    rfl
  rw [Matrix.det_of_isUpperTriangular hu]
  simp [realGauge,gauge,he]

theorem mixedRealGauge_entrance {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (t : ℝ) {N : ℕ} (q i : Fin (N+1)) (x : ℕ) :
    (∑ j : Fin (N+1), realGauge (packedMixedInverseCoeff α β t) (N+1) i j *
      VirtualArrayCorrelations.entrance a j (q,x)) =
      if i ≤ q then (packedMixedPhi a I α β t (q.val-i.val) x).re else 0 := by
  have h := congrArg Complex.re (mixedGauge_entrance hCI t q i x)
  by_cases hi : i ≤ q
  · rw [ite_eq_left hi] at h ⊢
    simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero,realGauge] using h
  · rw [ite_eq_right hi] at h ⊢
    simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero,Complex.zero_re,realGauge] using h

/-- The checked inner basis and biorthogonality identify the inverse of the
actual real virtual Gram. Row and column orders are both descending. -/
theorem realGauge_mul_gram {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (hα : ∀ b ∈ α, 0 ≤ b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (t : ℝ) (N : ℕ) :
    realGauge (packedMixedInverseCoeff α β t) (N+1) * gram a C α β t N = 1 := by
  have htop (i : Fin (N+1)) (x : ℕ) :
      (∑ k : Fin (N+1), realGauge (packedMixedInverseCoeff α β t) (N+1) i k *
        DetStructures.CV.virtualConvolution a.toDetEnvironment k.rev.val x) =
      (packedMixedPhi a I α β t i.rev.val x).re := by
    have h := mixedRealGauge_entrance hCI t (Fin.last N) i x
    have hk : ∀ k : Fin (N+1), k.val ≤ N := fun k => Nat.le_of_lt_succ k.isLt
    simpa only [VirtualArrayCorrelations.entrance,Fin.val_last,hk,ite_true,
      Fin.le_last,Fin.val_rev,Nat.add_sub_add_right] using h
  ext i j
  rw [Matrix.mul_apply]
  have hs := hasSum_sum (s := Finset.univ) (fun k _ =>
    (gram_hasSum hCI hα hβ t N k j).mul_left
      (realGauge (packedMixedInverseCoeff α β t) (N+1) i k))
  have hf (x : ℕ) :
      (∑ k : Fin (N+1), realGauge (packedMixedInverseCoeff α β t) (N+1) i k *
        (DetStructures.CV.virtualConvolution a.toDetEnvironment k.rev.val x * terminal a C α β t N j x)) =
      (packedMixedPhi a I α β t i.rev.val x).re * (packedMixedPsi a C α β t (j.rev.val : ℤ) x).re := by
    simp only [← mul_assoc,← Finset.sum_mul,terminal]
    rw [htop]
  have hs' := hs.congr_fun (fun x => (hf x).symm)
  have hb := (packedMixed_biorthogonal_re_hasSum hCI hα hβ t j.rev.val i.rev.val).2
  have hb' : HasSum (fun x => (packedMixedPhi a I α β t i.rev.val x).re *
      (packedMixedPsi a C α β t (j.rev.val : ℤ) x).re) (delta j.rev.val i.rev.val) := by
    simpa only [mul_comm] using hb
  have he := hs'.unique hb'
  rw [he]
  by_cases hij : i = j
  · subst j
    simp [delta]
  · have hr : j.rev.val ≠ i.rev.val := by
      intro hr
      exact hij ((Fin.rev_injective (Fin.ext hr)).symm)
    simp only [delta,ite_eq_right hr,Matrix.one_apply_ne hij]

theorem mixedGram_det {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (hα : ∀ b ∈ α, 0 ≤ b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (t : ℝ) (N : ℕ) : (gram a C α β t N).det = 1 := by
  have h := congrArg Matrix.det (realGauge_mul_gram hCI hα hβ t N)
  rw [Matrix.det_mul,realGauge_det _ (packedMixedInverseCoeff_zero α β t),one_mul,Matrix.det_one] at h
  exact h

theorem mixedGram_inv {a : Rates} {C I : Contour} {α β : List ℝ}
    (hCI : CorrelationContours a C I {b | b ∈ α} {b | b ∈ β})
    (hα : ∀ b ∈ α, 0 ≤ b) (hβ : ∀ b ∈ β, GeometricBound a b)
    (t : ℝ) (N : ℕ) :
    (gram a C α β t N)⁻¹ = realGauge (packedMixedInverseCoeff α β t) (N+1) :=
  Matrix.inv_eq_left_inv (realGauge_mul_gram hCI hα hβ t N)

end InhomogeneousModels.MixedPackedKernelAlgebra
