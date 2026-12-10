module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Finite inclusion–exclusion and the corresponding principal-minor
expansion for the complement of a determinantal occupation law. -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace KM.ScalingLimit

/-- The probability of simultaneous absence is the inclusion–exclusion sum
of simultaneous occupations. This includes the empty set of test sites. -/
theorem measureReal_all_absent {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (s : Finset ι) :
    μ.real {ω | ∀ i ∈ s, ω ∉ A i} =
      ∑ t ∈ s.powerset, (-1 : ℝ)^t.card * μ.real {ω | ∀ i ∈ t, ω ∈ A i} := by
  classical
  let mark (B : Set Ω) : Ω → ℝ := B.indicator 1
  have hInt (B : Set Ω) (hB : MeasurableSet B) : (∫ ω, mark B ω ∂μ) = μ.real B := by
    dsimp only [mark]
    rw [integral_indicator hB]
    exact setIntegral_one_eq_measureReal
  have hpos (t : Finset ι) : MeasurableSet {ω | ∀ i ∈ t, ω ∈ A i} := by
    convert t.measurableSet_biInter (fun i _ => hA i) using 1
    ext ω
    simp
  have hneg : MeasurableSet {ω | ∀ i ∈ s, ω ∉ A i} := by
    convert s.measurableSet_biInter (fun i _ => (hA i).compl) using 1
    ext ω
    simp
  rw [← hInt _ hneg]
  simp_rw [← hInt _ (hpos _), ← integral_const_mul]
  have hi (t : Finset ι) : Integrable
      (fun ω => (-1 : ℝ)^t.card * mark {ω | ∀ i ∈ t, ω ∈ A i} ω) μ :=
    ((integrable_const (1 : ℝ)).indicator (hpos t)).const_mul _
  rw [← integral_finsetSum _ (fun t _ => hi t)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => by
    have hp (t : Finset ι) : mark {ω | ∀ i ∈ t, ω ∈ A i} ω =
        ∏ i ∈ t, mark (A i) ω := by
      simp only [mark, Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq, Finset.prod_boole]
    have hn : mark {ω | ∀ i ∈ s, ω ∉ A i} ω =
        ∏ i ∈ s, (1 - mark (A i) ω) := by
      simp only [mark, Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
      have he (i : ι) : (1 : ℝ) - (if ω ∈ A i then 1 else 0) =
          if ω ∉ A i then 1 else 0 := by by_cases h : ω ∈ A i <;> simp [h]
      simp only [he, Finset.prod_boole]
    simp only [hp, hn]
    simpa only [Finset.prod_const_one, mul_one] using
      (Finset.prod_sub (fun _ : ι => (1 : ℝ)) (fun i => mark (A i) ω) s)

/-- Identity rows outside a principal submatrix give the full expansion of
`det (1 - A)` as the alternating sum of the principal minors. -/
theorem det_one_sub_eq_sum_principal_minors {ι 𝕜 : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing 𝕜] (A : Matrix ι ι 𝕜) :
    (1 - A).det = ∑ s : Finset ι, (-1 : 𝕜)^s.card *
      (A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
  let D := (Matrix.detRowAlternating : (ι → 𝕜) [⋀^ι]→ₗ[𝕜] 𝕜)
  rw [sub_eq_add_neg, add_comm]
  change D ((fun i => -A.row i) + (1 : Matrix ι ι 𝕜).row) = _
  rw [D.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  have he : s.piecewise (fun i => -A.row i) ((1 : Matrix ι ι 𝕜).row) =
      fun i => (if i ∈ s then (-1 : 𝕜) else 1) • s.piecewise A.row (1 : Matrix ι ι 𝕜).row i := by
    ext i j
    by_cases h : i ∈ s <;> simp [Finset.piecewise, h, Matrix.row]
  rw [he, D.map_smul_univ]
  simp only [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  congr 1
  exact Matrix.det_piecewise_one_eq_submatrix_det A s

/-- Complement on any finite list of test sites for which particle
correlations are known on each subset. -/
theorem measureReal_all_absent_eq_det {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : ι → Set Ω) (hS : ∀ i, MeasurableSet (S i)) (A : Matrix ι ι ℂ)
    (h : ∀ s : Finset ι, (μ.real {ω | ∀ i ∈ s, ω ∈ S i} : ℂ) =
      (A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det) :
    (μ.real {ω | ∀ i, ω ∉ S i} : ℂ) = (1 - A).det := by
  have ha := measureReal_all_absent μ S hS (Finset.univ : Finset ι)
  have hc := congrArg Complex.ofReal ha
  simp only [Finset.mem_univ, true_implies, Finset.powerset_univ, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one] at hc
  rw [hc, det_one_sub_eq_sum_principal_minors]
  exact Finset.sum_congr rfl (fun s _ => by rw [h s])

end KM.ScalingLimit
