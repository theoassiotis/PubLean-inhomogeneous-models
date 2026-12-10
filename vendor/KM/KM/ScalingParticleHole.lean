module

public import KM.ScalingOccupationCompact
public import KM.ScalingSingleLevel
public import KM.ScalingParticleHoleAlgebra

/-! The single-level interpretation in Remark 10.6 for the actual limiting
occupation probability. Both identities use the same law. Occupied and
vacant events are finite observations on the chosen row. -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace KM.ScalingLimit

/-- Simultaneous particle occupations use the lower-tail determinantal
kernel in the source orthonormal basis. -/
theorem singleLevelParticleCorrelations {R : Rates} (hR : PositiveRates R)
    {w : Measure ℝ} {α : ℝ} {μ : Measure Configuration}
    (hμ : OccupationCorrelations μ (correctedKernel R w α))
    (l : Level) {k : ℕ} (z : Fin k → ℕ) (hz : Function.Injective z) :
    (μ.real {ω | ∀ i, ω (l, z i) = true} : ℂ) =
      (Matrix.of fun i j => (singleLevelParticleKernel R w α l (z i) (z j) : ℂ)).det := by
  have h := hμ k (fun i => (l, z i)) (fun a b hab => hz (congrArg Prod.snd hab))
  rw [h]
  symm
  simp_rw [singleLevelParticleKernel_eq_gauge R hR]
  apply KernelGauge.det_gauge
  intro i
  exact Complex.ofReal_ne_zero.mpr (orthonormalGauge_ne_zero R hR l (z i))

/-- Simultaneous holes on one row use the orthonormal upper-tail kernel.
Each subdeterminant in inclusion–exclusion uses the same finite set of sites
as its occupation event. -/
theorem singleLevelHoleCorrelations {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    {α : ℝ} {μ : Measure Configuration} [IsProbabilityMeasure μ]
    (hμ : OccupationCorrelations μ (correctedKernel R w α))
    (l : Level) {k : ℕ} (z : Fin k → ℕ) (hz : Function.Injective z) :
    (μ.real {ω | ∀ i, ω (l, z i) = false} : ℂ) =
      (Matrix.of fun i j => (singleLevelHoleKernel R w α l (z i) (z j) : ℂ)).det := by
  classical
  let S (i : Fin k) : Set Configuration := {ω | ω (l, z i) = true}
  let A := Matrix.of fun i j => (singleLevelParticleKernel R w α l (z i) (z j) : ℂ)
  have hS (i : Fin k) : MeasurableSet (S i) := by
    change MeasurableSet ((fun ω : Configuration => ω (l, z i)) ⁻¹' ({true} : Set Bool))
    exact (measurable_pi_apply (l, z i)) (measurableSet_singleton true)
  have hsub (s : Finset (Fin k)) : (μ.real {ω | ∀ i ∈ s, ω ∈ S i} : ℂ) =
      (A.submatrix (Subtype.val : s → Fin k) (Subtype.val : s → Fin k)).det := by
    let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
    have hh := singleLevelParticleCorrelations hR hμ l (fun i => z (e i).val)
      (fun a b hab => e.injective (Subtype.ext (hz hab)))
    have he : {ω : Configuration | ∀ (i : Fin (Fintype.card s)), ω (l, z (e i).val) = true} =
        {ω | ∀ i ∈ s, ω ∈ S i} := by
      ext ω
      simp only [Set.mem_ofPred_eq, S]
      constructor
      · intro h i hi
        obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
        simpa only [hj] using h j
      · intro h i
        exact h (e i).val (e i).property
    rw [← he, hh]
    exact Matrix.det_submatrix_equiv_self e
      (A.submatrix (Subtype.val : s → Fin k) (Subtype.val : s → Fin k))
  have h := measureReal_all_absent_eq_det μ S hS A hsub
  have he : {ω : Configuration | ∀ i, ω (l, z i) = false} = {ω | ∀ i, ω ∉ S i} := by
    ext ω
    simp [S, Bool.not_eq_true]
  rw [he, h]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, A, Matrix.of_apply, Matrix.one_apply,
    singleLevelHoleKernel_eq_complement hR hL hw, Complex.ofReal_sub,
    apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one, hz.eq_iff]

                                                                          
                                                                   
theorem limitingOccupationLaw_particle_hole (E : BoundedPaths.Environment)
    {r τ η : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r)
    (hτ : 0 < τ) (hη : 0 < η) (l : Level)
    {k : ℕ} (z : Fin k → ℕ) (hz : Function.Injective z) :
    let μ : Measure Configuration := limitingOccupationLaw E τ η
    let w := BoundedSpectralMeasure.measure E
    ((μ.real {ω | ∀ i, ω (l, z i) = true} : ℂ) =
      (Matrix.of fun i j => (singleLevelParticleKernel E.rates w (η/τ) l (z i) (z j) : ℂ)).det) ∧
    ((μ.real {ω | ∀ i, ω (l, z i) = false} : ℂ) =
      (Matrix.of fun i j => (singleLevelHoleKernel E.rates w (η/τ) l (z i) (z j) : ℂ)).det) := by
  have h := limitingOccupationLaw_correlations E hr hτ hη
  exact ⟨singleLevelParticleCorrelations E.positive h l z hz,
    singleLevelHoleCorrelations E.positive E.halfLine
      (BoundedSpectralMeasure.specification E) h l z hz⟩

theorem compactOccupationLaw_particle_hole {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support)
    {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) (l : Level)
    {k : ℕ} (z : Fin k → ℕ) (hz : Function.Injective z) :
    let μ : Measure Configuration := compactOccupationLaw hR hL hw hc τ η
    ((μ.real {ω | ∀ i, ω (l, z i) = true} : ℂ) =
      (Matrix.of fun i j => (singleLevelParticleKernel R w (η/τ) l (z i) (z j) : ℂ)).det) ∧
    ((μ.real {ω | ∀ i, ω (l, z i) = false} : ℂ) =
      (Matrix.of fun i j => (singleLevelHoleKernel R w (η/τ) l (z i) (z j) : ℂ)).det) := by
  have h := compactOccupationLaw_correlations hR hL hw hc hτ hη
  exact ⟨singleLevelParticleCorrelations hR h l z hz,
    singleLevelHoleCorrelations hR hL hw h l z hz⟩

end KM.ScalingLimit
