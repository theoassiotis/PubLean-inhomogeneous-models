module

public import KM.CompactSpectralUniqueness
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Order.ProjIcc

                                                                      
                                                                          
                                                                         
                                                                           
                                  

                                                                           
                                                                   
                                                                            
                                                                          
                                                 
@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter Set
open scoped Topology BoundedContinuousFunction NNReal ENNReal
namespace KM.CompactSpectralLimit

def intervalPolynomial (p : Polynomial ℝ) (a b : ℝ) (hab : a ≤ b) : ℝ →ᵇ ℝ :=
  (BoundedContinuousFunction.mkOfCompact
    (⟨fun x : Set.Icc a b => p.eval x.val,
      p.continuous.comp continuous_subtype_val⟩ : C(Set.Icc a b, ℝ))).compContinuous
        ⟨Set.projIcc a b hab, continuous_projIcc⟩

theorem intervalPolynomial_eq (p : Polynomial ℝ) {a b : ℝ} (hab : a ≤ b)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : intervalPolynomial p a b hab x = p.eval x := by
  simp [intervalPolynomial, Set.projIcc_of_mem hab hx]

theorem ae_mem_interval (μ : Measure ℝ) {a b : ℝ}
    (hμ : μ (Set.Icc a b)ᶜ = 0) : ∀ᵐ x ∂μ, x ∈ Set.Icc a b := by
  rw [ae_iff]
  exact hμ

theorem intervalPolynomial_ae (p : Polynomial ℝ) (μ : Measure ℝ) {a b : ℝ}
    (hab : a ≤ b) (hμ : μ (Set.Icc a b)ᶜ = 0) :
    (fun x => intervalPolynomial p a b hab x) =ᵐ[μ] (fun x => p.eval x) := by
  filter_upwards [ae_mem_interval μ hμ] with x hx
  exact intervalPolynomial_eq p hab hx

theorem integrable_polynomial (p : Polynomial ℝ) (μ : ProbabilityMeasure ℝ) {a b : ℝ}
    (hab : a ≤ b) (hμ : (μ : Measure ℝ) (Set.Icc a b)ᶜ = 0) :
    Integrable (fun x => p.eval x) (μ : Measure ℝ) :=
  ((intervalPolynomial p a b hab).integrable (μ : Measure ℝ)).congr
    (intervalPolynomial_ae p μ hab hμ)

theorem integral_intervalPolynomial (p : Polynomial ℝ) (μ : ProbabilityMeasure ℝ)
    {a b : ℝ} (hab : a ≤ b) (hμ : (μ : Measure ℝ) (Set.Icc a b)ᶜ = 0) :
    (∫ x, intervalPolynomial p a b hab x ∂(μ : Measure ℝ)) =
      ∫ x, p.eval x ∂(μ : Measure ℝ) :=
  integral_congr_ae (intervalPolynomial_ae p μ hab hμ)

/-- Probabilities concentrated on a fixed closed interval form a compact
set in the actual weak topology of probability measures. -/
theorem isCompact_probabilities (a b : ℝ) :
    IsCompact {μ : ProbabilityMeasure ℝ | (μ : Measure ℝ) (Set.Icc a b)ᶜ = 0} := by
  have h := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (E := ℝ) (u := fun _ : ℕ => (0 : ℝ≥0)) (K := fun _ : ℕ => Set.Icc a b)
    tendsto_const_nhds (fun _ => isCompact_Icc) (Or.inl inferInstance)
  convert h using 1
  ext μ
  simp only [Set.mem_ofPred_eq, le_zero_iff, forall_const]
  exact (ProbabilityMeasure.null_iff_toMeasure_null μ _).symm

/-- A concrete finite-approximation interface. Its eventual orthogonality
inputs must be supplied by checked finite matrices before applying it to
claim source spectral existence. -/
theorem exists_spectralMeasure_of_approximations (R : Rates) (B : ℝ) (hB : 0 ≤ B)
    (μ : ℕ → ProbabilityMeasure ℝ)
    (hμ : ∀ N, (μ N : Measure ℝ) (Set.Icc 0 B)ᶜ = 0)
    (horth : ∀ i j : ℕ, ∀ᶠ N in atTop,
      (∫ x, (Q R false i).eval x * (Q R false j).eval x ∂(μ N : Measure ℝ)) =
        if i = j then (weight R j)⁻¹ else 0) :
    ∃ w : Measure ℝ, SpectralMeasureSpec R w ∧ IsCompact w.support ∧
      w.support ⊆ Set.Icc 0 B := by
  obtain ⟨ν, hν, φ, hφ, hlim⟩ := (isCompact_probabilities 0 B).tendsto_subseq hμ
  have hsupp : (ν : Measure ℝ).support ⊆ Set.Icc 0 B :=
    (ν : Measure ℝ).support_subset_of_isClosed isClosed_Icc (ae_mem_interval ν hν)
  refine ⟨ν, ⟨inferInstance, ?_, ?_⟩,
    isCompact_Icc.of_isClosed_subset (ν : Measure ℝ).isClosed_support hsupp, hsupp⟩
  · apply measure_mono_null _ hν
    intro x hx hxin
    exact (not_le_of_gt hx) hxin.1
  · intro i j
    let p : Polynomial ℝ := Q R false i * Q R false j
    have hp (x : ℝ) : p.eval x = (Q R false i).eval x * (Q R false j).eval x := eval_mul
    refine ⟨?_, ?_⟩
    · simpa only [hp] using integrable_polynomial p ν hB hν
    · have hl := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
        (intervalPolynomial p 0 B hB)
      have he : (fun n : ℕ => ∫ x, intervalPolynomial p 0 B hB x ∂(μ (φ n) : Measure ℝ))
          =ᶠ[atTop] (fun _ => if i = j then (weight R j)⁻¹ else 0) := by
        filter_upwards [hφ.tendsto_atTop.eventually (horth i j)] with n hn
        rw [integral_intervalPolynomial p (μ (φ n)) hB (hμ (φ n))]
        simpa only [hp] using hn
      have hc := tendsto_const_nhds.congr' he.symm
      have hv := tendsto_nhds_unique hl hc
      rw [integral_intervalPolynomial p ν hB hν] at hv
      simpa only [hp] using hv

end KM.CompactSpectralLimit
