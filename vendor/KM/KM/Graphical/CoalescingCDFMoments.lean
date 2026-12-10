module

public import KM.Graphical.CoalescingCDFAlgebra
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Transfer from expectations of the ordered subminors of a matrix to
the expectation of a determinant after a deterministic correction.
A Laplace expansion eliminates each deterministic row in turn. -/
@[expose] public section
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace KM.Graphical.CoalescingCDFMoments

theorem norm_det_le_permutations {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    ‖A.det‖ ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [norm_mul, show ‖((Equiv.Perm.sign σ : ℤˣ) : ℝ)‖ = 1 by
        exact abs_unit_intCast _, one_mul, norm_prod]
      calc
        _ ≤ ∏ _i : Fin n, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hA (σ i) i)
        _ = 1 := by simp
    _ = _ := by simp

theorem integrable_det {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hm : ∀ i j, Measurable fun ω => A ω i j)
    (hb : ∀ ω i j, ‖A ω i j‖ ≤ 1) :
    Integrable (fun ω => (A ω).det) μ := by
  have hdet : Measurable (fun ω => (A ω).det) := by
    simp_rw [Matrix.det_apply']
    exact Finset.measurable_sum _ fun σ _ =>
      measurable_const.mul (Finset.measurable_prod _ fun i _ => hm (σ i) i)
  exact Integrable.of_bound hdet.aestronglyMeasurable _
    (Filter.Eventually.of_forall fun ω => norm_det_le_permutations _ (hb ω))

/-- The two matrices supply the selected and complementary rows. -/
def mixed {n : ℕ} (s : Finset (Fin n)) (A C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => if i ∈ s then A i j else C i j

/-- Ordered subminor expectations determine every determinant with some
random rows and some deterministic rows. -/
theorem integral_mixed_det {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ}
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) (B C : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) (hm : ∀ i j, Measurable fun ω => A ω i j)
    (hA : ∀ ω i j, ‖A ω i j‖ ≤ 1) (hC : ∀ i j, ‖C i j‖ ≤ 1)
    (hminor : ∀ {m : ℕ} (e f : Fin m → Fin n), StrictMono e → StrictMono f →
      (∫ ω, ((A ω).submatrix e f).det ∂μ) = (B.submatrix e f).det) :
    (∫ ω, (mixed s (A ω) C).det ∂μ) = (mixed s B C).det := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hall : s = Finset.univ
    · have hu (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
          mixed s D C = D := by
        ext i j
        simp [mixed, hall]
      simp only [hu]
      exact hminor id id strictMono_id strictMono_id
    obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), i ∉ s := by
      by_contra! h
      exact hall (Finset.eq_univ_of_forall h)
    let s' : Finset (Fin n) := Finset.univ.filter fun k => i.succAbove k ∈ s
    have hs (k : Fin n) : k ∈ s' ↔ i.succAbove k ∈ s := by simp [s']
    have hsub (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (j : Fin (n + 1)) :
        (mixed s M C).submatrix i.succAbove j.succAbove =
          mixed s' (M.submatrix i.succAbove j.succAbove) (C.submatrix i.succAbove j.succAbove) := by
      ext k l
      simp [mixed, hs]
    have hremove (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
        (mixed s M C).det = ∑ j : Fin (n + 1), (-1 : ℝ) ^ (i + j : ℕ) * C i j *
          (mixed s' (M.submatrix i.succAbove j.succAbove)
            (C.submatrix i.succAbove j.succAbove)).det := by
      rw [Matrix.det_succ_row _ i]
      exact Finset.sum_congr rfl (fun j _ => by
        rw [hsub]
        have hrow : mixed s M C i j = C i j := by simp [mixed, hi]
        rw [hrow])
    have hint (j : Fin (n + 1)) :
        Integrable (fun ω => (mixed s' ((A ω).submatrix i.succAbove j.succAbove)
          (C.submatrix i.succAbove j.succAbove)).det) μ := by
      apply integrable_det μ
      · intro k l
        by_cases hk : k ∈ s'
        · simpa [mixed, hk] using hm (i.succAbove k) (j.succAbove l)
        · simp [mixed, hk]
      · intro ω k l
        by_cases hk : k ∈ s'
        · simpa [mixed, hk] using hA ω (i.succAbove k) (j.succAbove l)
        · simpa [mixed, hk] using hC (i.succAbove k) (j.succAbove l)
    simp_rw [hremove]
    rw [integral_finsetSum _ fun j _ => (hint j).const_mul _]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
    congr 1
    apply ih (fun ω => (A ω).submatrix i.succAbove j.succAbove)
      (B.submatrix i.succAbove j.succAbove) (C.submatrix i.succAbove j.succAbove) s'
      (fun k l => hm (i.succAbove k) (j.succAbove l))
      (fun ω k l => hA ω (i.succAbove k) (j.succAbove l))
      (fun k l => hC (i.succAbove k) (j.succAbove l))
    intro m e f he hf
    exact hminor (i.succAbove ∘ e) (j.succAbove ∘ f)
      ((Fin.strictMono_succAbove i).comp he) ((Fin.strictMono_succAbove j).comp hf)

/-- An ordered-subminor moment identity is stable under a deterministic
entrywise matrix correction. -/
theorem integral_corrected_det {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ}
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) (B C : Matrix (Fin n) (Fin n) ℝ)
    (hm : ∀ i j, Measurable fun ω => A ω i j)
    (hA : ∀ ω i j, ‖A ω i j‖ ≤ 1) (hC : ∀ i j, ‖C i j‖ ≤ 1)
    (hminor : ∀ {m : ℕ} (e f : Fin m → Fin n), StrictMono e → StrictMono f →
      (∫ ω, ((A ω).submatrix e f).det ∂μ) = (B.submatrix e f).det) :
    (∫ ω, (A ω + C).det ∂μ) = (B + C).det := by
  have he (M : Matrix (Fin n) (Fin n) ℝ) :
      (M + C).det = ∑ s : Finset (Fin n), (mixed s M C).det :=
    by
      let X : Fin n → Fin n → ℝ := M
      let Y : Fin n → Fin n → ℝ := C
      calc
        _ = Matrix.detRowAlternating (X + Y) := rfl
        _ = ∑ s : Finset (Fin n), Matrix.detRowAlternating (s.piecewise X Y) :=
          Matrix.detRowAlternating.map_add_univ X Y
        _ = _ := by
          apply Finset.sum_congr rfl
          intro s _
          have he : s.piecewise X Y = (mixed s M C : Fin n → Fin n → ℝ) := by
            funext i j
            by_cases hi : i ∈ s <;> simp [mixed, Finset.piecewise, hi, X, Y]
          rw [he]
          rfl
  simp_rw [he]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun s _ => integral_mixed_det μ A B C s hm hA hC hminor
  · intro s _
    apply integrable_det μ
    · intro i j
      by_cases hi : i ∈ s
      · simpa [mixed, hi] using hm i j
      · simp [mixed, hi]
    · intro ω i j
      by_cases hi : i ∈ s
      · simpa [mixed, hi] using hA ω i j
      · simpa [mixed, hi] using hC i j

end KM.Graphical.CoalescingCDFMoments
