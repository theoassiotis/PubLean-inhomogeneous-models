module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

                                                                                     
                                                                             
                                                                           
                                                      
                                         
  

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace KM.WeakMomentCompactness

/-- An explicit second-moment Markov bound outside a symmetric compact interval. -/
theorem measure_compl_Icc_le_secondMoment_div_sq (ν : ProbabilityMeasure ℝ)
    (hi : Integrable (fun x : ℝ ↦ x ^ 2) (ν : Measure ℝ)) {R : ℝ} (hR : 0 < R) :
    (ν : Measure ℝ) (Icc (-R) R)ᶜ ≤
      ENNReal.ofReal ((∫ x : ℝ, x ^ 2 ∂(ν : Measure ℝ)) / R ^ 2) := by
  have hset : (Icc (-R) R)ᶜ ⊆ {x : ℝ | R ^ 2 ≤ x ^ 2} := by
    intro x hx
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx <;> change R ^ 2 ≤ x ^ 2 <;> nlinarith
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := (ν : Measure ℝ)) (.of_forall fun x : ℝ ↦ sq_nonneg x) hi (R ^ 2)
  have hb : (ν : Measure ℝ).real (Icc (-R) R)ᶜ ≤
      (∫ x : ℝ, x ^ 2 ∂(ν : Measure ℝ)) / R ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hR)).2
    calc
      (ν : Measure ℝ).real (Icc (-R) R)ᶜ * R ^ 2 =
          R ^ 2 * (ν : Measure ℝ).real (Icc (-R) R)ᶜ := mul_comm _ _
      _ ≤ R ^ 2 * (ν : Measure ℝ).real {x : ℝ | R ^ 2 ≤ x ^ 2} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hset) (sq_nonneg _)
      _ ≤ ∫ x : ℝ, x ^ 2 ∂(ν : Measure ℝ) := hmark
  calc
    (ν : Measure ℝ) (Icc (-R) R)ᶜ =
        ENNReal.ofReal ((ν : Measure ℝ).real (Icc (-R) R)ᶜ) :=
      (ofReal_measureReal (by finiteness)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hb

/-- Actual uniformly bounded second moments yield a tight family of measures. -/
theorem isTightMeasureSet_range_of_secondMoment_bound
    (μs : ℕ → ProbabilityMeasure ℝ)
    (hi : ∀ n, Integrable (fun x : ℝ ↦ x ^ 2) (μs n : Measure ℝ))
    {C : ℝ} (hb : ∀ n, ∫ x : ℝ, x ^ 2 ∂(μs n : Measure ℝ) ≤ C) :
    IsTightMeasureSet (range (fun n ↦ (μs n : Measure ℝ))) := by
  have hC : 0 ≤ C := (integral_nonneg (fun x : ℝ ↦ sq_nonneg x)).trans (hb 0)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ0, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hδ : 0 < (δ : ℝ) := by exact_mod_cast hδ0
  let R : ℝ := 1 + C / δ
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [div_nonneg hC hδ.le]
  have hR : 0 < R := by linarith
  have hsmall : C / R ^ 2 ≤ (δ : ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hR)).2
    have heq : (δ : ℝ) * R = δ + C := by dsimp [R]; field_simp
    have hrr : R ≤ R ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hR1) hR.le]
    have hmul := mul_le_mul_of_nonneg_left hrr hδ.le
    linarith
  refine ⟨Icc (-R) R, isCompact_Icc, ?_⟩
  rintro ν ⟨n, rfl⟩
  calc
    (μs n : Measure ℝ) (Icc (-R) R)ᶜ ≤
        ENNReal.ofReal ((∫ x : ℝ, x ^ 2 ∂(μs n : Measure ℝ)) / R ^ 2) :=
      measure_compl_Icc_le_secondMoment_div_sq (μs n) (hi n) hR
    _ ≤ ENNReal.ofReal (C / R ^ 2) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hb n) (sq_nonneg _))
    _ ≤ ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_le_ofReal hsmall
    _ ≤ ε := by simpa using hδε.le

/-- Uniformly bounded second moments give an actual weakly converging
subsequence of the supplied probability measures. -/
theorem exists_weakly_convergent_subsequence_of_secondMoment_bound
    (μs : ℕ → ProbabilityMeasure ℝ)
    (hi : ∀ n, Integrable (fun x : ℝ ↦ x ^ 2) (μs n : Measure ℝ))
    {C : ℝ} (hb : ∀ n, ∫ x : ℝ, x ^ 2 ∂(μs n : Measure ℝ) ≤ C) :
    ∃ μ : ProbabilityMeasure ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (μs ∘ φ) atTop (𝓝 μ) := by
  have htight := isTightMeasureSet_range_of_secondMoment_bound μs hi hb
  have hcompact : IsCompact (closure (range μs)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert htight using 1
    ext ν
    simp only [mem_ofPred_eq, mem_range, exists_exists_eq_and]
  obtain ⟨μ, _, φ, hφ, hlim⟩ := hcompact.tendsto_subseq
    (fun n ↦ subset_closure (mem_range_self n))
  exact ⟨μ, φ, hφ, hlim⟩

                                                                               
                                                                               
theorem measure_Iio_zero_of_weak_limit
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hweak : Tendsto μs atTop (𝓝 μ))
    (hnonneg : ∀ n, (μs n : Measure ℝ) (Iio 0) = 0) :
    (μ : Measure ℝ) (Iio 0) = 0 := by
  apply le_antisymm _ zero_le
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak
    (G := Iio 0) isOpen_Iio
  simpa only [hnonneg, liminf_const] using h

end KM.WeakMomentCompactness
