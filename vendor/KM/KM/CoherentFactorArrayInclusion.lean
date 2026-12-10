module

public import KM.CoherentFactorLawSource
public import KM.SourceCorrelationLimits

/-! Source inclusion events for the actual coherent Gibbs law.
Every finite occupancy event is determined by some finite prefix. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace KM.CoherentFactorLaw
open CountableGibbsCorrelations

theorem arrayMeasure_original_inclusion
    {R : Rates} (hL : R.lattice = .halfLine) (hA : AdmissibleRates R)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (P : CoherentFactorLaw.Parameters R)
    (n : ℕ) {k : ℕ} (z : Fin k → Fin (2*n+1) × ℕ) :
    (arrayMeasure hL hA hw P).real (infiniteInclusionEvent z) =
      (CoherentFactorLaw.original hL hA hw P n).toMeasure.real (inclusionEventNat z) := by
  have h := congrArg (fun μ : Measure (State (2*n+1)) => μ.real (inclusionEventNat z))
    (arrayMeasure_map_restrict hL hA hw P (2*n+1))
  rw [Measure.real, Measure.map_apply (InfiniteArrayDecode.measurable_restrictArray _)
    (Set.to_countable _).measurableSet, restriction_preimage_inclusion, finiteLaw,
    finitePMF_original] at h
  exact h

theorem arrayMeasure_dual_inclusion
    {R : Rates} (hL : R.lattice = .halfLine) (hA : AdmissibleRates R)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (P : CoherentFactorLaw.Parameters R)
    (n : ℕ) {k : ℕ} (z : Fin k → Fin (2*n+2) × ℕ) :
    (arrayMeasure hL hA hw P).real (infiniteInclusionEvent z) =
      (CoherentFactorLaw.dual hL hA hw P n).toMeasure.real (inclusionEventNat z) := by
  have h := congrArg (fun μ : Measure (State (2*n+2)) => μ.real (inclusionEventNat z))
    (arrayMeasure_map_restrict hL hA hw P (2*n+2))
  rw [Measure.real, Measure.map_apply (InfiniteArrayDecode.measurable_restrictArray _)
    (Set.to_countable _).measurableSet, restriction_preimage_inclusion, finiteLaw,
    finitePMF_dual] at h
  exact h

/-- A probability proof on all finite original-top Gibbs laws gives
the infinite-array source correlation formula for one common kernel. -/
theorem correlations_of_original_inclusion
    {R : Rates} (hL : R.lattice = .halfLine) (hA : AdmissibleRates R)
    {w : Measure ℝ} (hw : SpectralMeasureSpec R w) (P : CoherentFactorLaw.Parameters R)
    (K : Point → Point → ℂ)
    (h : ∀ (n k : ℕ) (z : Fin k → Fin (2*n+1) × ℕ), Function.Injective z →
      ((CoherentFactorLaw.original hL hA hw P n).toMeasure.real (inclusionEventNat z) : ℂ) =
        (Matrix.of fun i j => K (sourcePoint (z i)) (sourcePoint (z j))).det) :
    Correlations (arrayMeasure hL hA hw P) K := by
  intro k z hz
  obtain ⟨n, hdepth⟩ := SourceCorrelationLimits.exists_original_depth z
  let v : Fin k → Fin (2*n+1) × ℕ :=
    fun i => SourceCorrelationLimits.finitePoint (z i) (hdepth i)
  have hv : Function.Injective v := SourceCorrelationLimits.finitePointList_injective z hz hdepth
  have hvz (i : Fin k) : sourcePoint (v i) = z i :=
    SourceCorrelationLimits.sourcePoint_finitePoint (z i) (hdepth i)
  have hi := arrayMeasure_original_inclusion hL hA hw P n v
  unfold infiniteInclusionEvent at hi
  simp only [hvz] at hi
  rw [hi]
  have he := h n k v hv
  change _ = Matrix.det (fun i j => K (sourcePoint (v i)) (sourcePoint (v j))) at he
  simpa only [hvz] using he

#print axioms correlations_of_original_inclusion
end KM.CoherentFactorLaw
