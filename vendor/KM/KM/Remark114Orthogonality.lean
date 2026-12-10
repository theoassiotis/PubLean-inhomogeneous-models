module

public import KM.Remark114Basis
public import Mathlib.MeasureTheory.Integral.Pi

/-! Determinant orthogonality for the actual original-row
Karlin–McGregor basis. Multiplying by the Vandermonde before integrating
also covers repeated spectral coordinates. -/

@[expose] public section

noncomputable section

open MeasureTheory Finset Set
open scoped BigOperators

namespace KM.Remark114

open CoherentSpectralMass
open DetStructures.KM.CountableCauchyBinet (Ordered)

abbrev spectralProduct (w : Measure ℝ) (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ => w)

def determinantMode (R : Rates) {k : ℕ} (ν : Ordered k) (x : Fin k → ℝ) : ℝ :=
  (PackedPolynomial.evaluationMatrix R false ν.val x).det

private abbrev sign {k : ℕ} (σ : Equiv.Perm (Fin k)) : ℝ :=
  ((Equiv.Perm.sign σ : ℤ) : ℝ)

private def term (R : Rates) {k : ℕ} (ν κ : Ordered k)
    (σ τ : Equiv.Perm (Fin k)) (x : Fin k → ℝ) : ℝ :=
  sign σ * sign τ *
    ∏ i, (Q R false (ν.val (σ i))).eval (x i) * (Q R false (κ.val (τ i))).eval (x i)

private theorem integrable_term {R : Rates} {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    {k : ℕ} (ν κ : Ordered k) (σ τ : Equiv.Perm (Fin k)) :
    Integrable (term R ν κ σ τ) (spectralProduct w k) := by
  have : IsProbabilityMeasure w := hw.1
  exact (Integrable.fintype_prod (fun i =>
    (hw.2.2 (ν.val (σ i)) (κ.val (τ i))).1)).const_mul _

private theorem det_mul_det_eq_sum (R : Rates) {k : ℕ} (ν κ : Ordered k) (x : Fin k → ℝ) :
    determinantMode R ν x * determinantMode R κ x =
      ∑ σ, ∑ τ, term R ν κ σ τ x := by
  unfold determinantMode
  rw [Matrix.det_apply', Matrix.det_apply', Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  simp only [term, Finset.prod_mul_distrib, PackedPolynomial.evaluationMatrix, Matrix.of_apply]
  ring

private theorem integral_det_mul_det_sum {R : Rates} {w : Measure ℝ}
    (hw : SpectralMeasureSpec R w) {k : ℕ} (ν κ : Ordered k) :
    ∫ x, determinantMode R ν x * determinantMode R κ x ∂spectralProduct w k =
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k), sign σ * sign τ *
        ∏ i, if ν.val (σ i) = κ.val (τ i) then (weight R (κ.val (τ i)))⁻¹ else 0 := by
  have : IsProbabilityMeasure w := hw.1
  simp_rw [det_mul_det_eq_sum]
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ =>
    integrable_term hw ν κ σ τ))]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_finsetSum _ (fun τ _ => integrable_term hw ν κ σ τ)]
  apply Finset.sum_congr rfl
  intro τ _
  change (∫ x, (sign σ * sign τ) *
      ∏ i, (Q R false (ν.val (σ i))).eval (x i) * (Q R false (κ.val (τ i))).eval (x i)
    ∂spectralProduct w k) = _
  rw [integral_const_mul]
  have hp := integral_fintype_prod_eq_prod (μ := fun _ : Fin k => w)
    (fun i x => (Q R false (ν.val (σ i))).eval x * (Q R false (κ.val (τ i))).eval x)
  apply congrArg (fun y : ℝ => sign σ * sign τ * y)
  refine hp.trans (Finset.prod_congr rfl fun i _ => ?_)
  exact (hw.2.2 (ν.val (σ i)) (κ.val (τ i))).2

theorem integrable_det_mul_det {R : Rates} {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    {k : ℕ} (ν κ : Ordered k) :
    Integrable (fun x => determinantMode R ν x * determinantMode R κ x) (spectralProduct w k) := by
  simp_rw [det_mul_det_eq_sum]
  exact integrable_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ =>
    integrable_term hw ν κ σ τ))

private theorem ordered_eq_of_match {k : ℕ} (ν κ : Ordered k) (σ τ : Equiv.Perm (Fin k))
    (h : ∀ i, ν.val (σ i) = κ.val (τ i)) : ν = κ := by
  apply Subtype.ext
  apply (ν.2.range_inj_of_wellFoundedLT κ.2).mp
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨τ (σ.symm i), by simpa only [Equiv.apply_symm_apply] using (h (σ.symm i)).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨σ (τ.symm i), by simpa only [Equiv.apply_symm_apply] using h (τ.symm i)⟩

private theorem sign_mul_self {k : ℕ} (σ : Equiv.Perm (Fin k)) : sign σ * sign σ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [sign, h]

/-- Orthogonality and the exact positive squared norm of the
determinantal modes with increasing frequency rows. -/
theorem integral_det_mul_det {R : Rates} {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    {k : ℕ} (ν κ : Ordered k) :
    ∫ x, determinantMode R ν x * determinantMode R κ x ∂spectralProduct w k =
      if ν = κ then (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * ∏ i, (weight R (ν.val i))⁻¹
      else 0 := by
  classical
  rw [integral_det_mul_det_sum hw]
  by_cases h : ν = κ
  · subst κ
    rw [ite_eq_left (rfl : ν = ν)]
    have hs (σ : Equiv.Perm (Fin k)) :
        (∑ τ : Equiv.Perm (Fin k), sign σ * sign τ *
          ∏ i, if ν.val (σ i) = ν.val (τ i) then (weight R (ν.val (τ i)))⁻¹ else 0) =
          ∏ i, (weight R (ν.val i))⁻¹ := by
      rw [Finset.sum_eq_single σ]
      · simp only [sign_mul_self, one_mul, ite_true]
        exact Equiv.prod_comp σ (fun i => (weight R (ν.val i))⁻¹)
      · intro τ _ hτσ
        obtain ⟨i, hi⟩ := Function.ne_iff.mp (show (τ : Fin k → Fin k) ≠ σ from
          fun e => hτσ (Equiv.ext (congrFun e)))
        have hj : ν.val (σ i) ≠ ν.val (τ i) := fun e => hi (ν.2.injective e.symm)
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hj), mul_zero]
      · simp
    simp_rw [hs]
    simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro σ _
    apply Finset.sum_eq_zero
    intro τ _
    have hm : ¬∀ i, ν.val (σ i) = κ.val (τ i) := fun hp => h (ordered_eq_of_match ν κ σ τ hp)
    obtain ⟨i, hi⟩ := not_forall.mp hm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]

end KM.Remark114
