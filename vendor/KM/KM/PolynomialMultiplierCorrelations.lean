module

public import KM.PolynomialMultiplierEnsemble

/-! Finite Eynard–Mehta and the spatial-window limit for the actual coherent
factor Gibbs laws. The limit takes a fixed physical prefix and fixed sites.
No contour separation is used; the finite padded determinants retain the
exact scalar, and balanced products converge to the unconditioned event. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Polynomial Filter
open scoped BigOperators Matrix ENNReal Topology
namespace KM.PolynomialMultiplierTransfers
open FiniteAlternatingEnsemble FiniteGibbsCorrelations GibbsWindowExhaustion
open CountableGibbsCorrelations DetStructures.EynardMehta

private theorem finite_image_event_real {α : Type*} [Fintype α] {d : ℕ}
    (μ : PMF (State d)) (state : α → State d) (hs : Function.Injective state) (A : Set (State d)) :
    μ.toMeasure.real ((Finset.univ.image state : Set (State d)) ∩ A) =
      ∑ x : α, if state x ∈ A then (μ (state x)).toReal else 0 := by
  have he : (Finset.univ.image state : Set (State d)) ∩ A =
      ((Finset.univ.image state).filter fun a => a ∈ A : Set (State d)) := by
    ext a
    simp
  rw [Measure.real, he, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum (fun a _ => μ.apply_ne_top a), Finset.sum_filter, Finset.sum_image hs.injOn]

/-- Finite Eynard–Mehta applied to the exact encoded atom weights. This
also accounts for virtual rows of zero transfer weight, including all
chains outside the physical encoding. -/
private theorem finite_event_eq_scaled_det {α : Type*} [Fintype α]
    (E : BoundedPaths.Environment) (t : ℝ) (p : Polynomial ℝ) (n d B Q : ℕ)
    (μ : PMF (State d)) (state : α → State d) (hs : Function.Injective state)
    (encode : α → VirtualChain (B+Q) d) (hencode : Function.Injective encode)
    (hsupport : ∀ a : VirtualChain (B+Q) d,
      chainWeight (phi E.rates B Q) (injection B Q) d a ≠ 0 → ∃ x, encode x = a)
    (hatom : ∀ x, (μ (state x)).toReal =
      determinantWeight E.rates (finiteTerminal E t p n d B Q) (encode x) /
        PackedPolynomial.scalar E.rates (n+1))
    {k : ℕ} (z : Fin k → Fin d × Fin B) (hz : Function.Injective z)
    (hocc : ∀ x i, realTestPoint (Q := Q) (z i) ∈ chainOccupied d (encode x) ↔
      stateOccupied (state x) ((z i).1.val,(z i).2.val))
    (hZ : (finiteGram E t p n d B Q).det ≠ 0) :
    μ.toMeasure.real ((Finset.univ.image state : Set (State d)) ∩ inclusionEvent z) =
      (Matrix.of fun i j : Fin k => finiteKernel E t p n d B Q
        (realTestPoint (Q := Q) (z i)) (realTestPoint (Q := Q) (z j))).det *
        ((finiteGram E t p n d B Q).det / PackedPolynomial.scalar E.rates (n+1)) := by
  have hcorr := virtualEnsemble_testPoints (phi E.rates B Q) (injection B Q)
    (finiteTerminal E t p n d B Q) hZ (fun i => realTestPoint (Q := Q) (z i))
      ((realTestPoint_injective B Q d).comp hz)
  rw [tsum_fintype] at hcorr
  change _ = Matrix.det (fun i j : Fin k => virtualKernel (phi E.rates B Q) (injection B Q)
    (finiteTerminal E t p n d B Q) (realTestPoint (Q := Q) (z i))
    (realTestPoint (Q := Q) (z j))) * _
  rw [finite_image_event_real μ state hs, ← hcorr, Finset.sum_mul]
  apply Fintype.sum_of_injective encode hencode
  · intro a ha
    have hzero : chainWeight (phi E.rates B Q) (injection B Q) d a = 0 := by
      by_contra hn
      exact ha (hsupport a hn)
    simp [virtualEnsemble, hzero]
  · intro x
    rw [hatom]
    have he : (∀ i, realTestPoint (Q := Q) (z i) ∈ chainOccupied d (encode x)) ↔
        state x ∈ inclusionEvent z := by simpa [inclusionEvent] using forall_congr' (hocc x)
    by_cases h : state x ∈ inclusionEvent z
    · rw [ite_eq_left h, ite_eq_left (he.mpr h)]
      change determinantWeight E.rates (finiteTerminal E t p n d B Q) (encode x) /
        PackedPolynomial.scalar E.rates (n+1) = _ / (finiteGram E t p n d B Q).det * _
      field_simp [hZ, PackedSpectralLaw.scalar_ne_zero E (n+1)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (mt he.mp h), zero_mul]

private theorem window_event_tendsto {d : ℕ}
    (μ : PMF (State d)) (W : ℕ → Set (State d)) (hm : Monotone W)
    (hW : μ.support ⊆ ⋃ B, W B) (A : Set (State d)) :
    Tendsto (fun B => μ.toMeasure.real (W B ∩ A)) atTop (𝓝 (μ.toMeasure.real A)) := by
  have hWm : MeasurableSet (⋃ B, W B) := (Set.to_countable _).measurableSet
  have hae : ∀ᵐ a ∂μ.toMeasure, a ∈ ⋃ B, W B :=
    (mem_ae_iff_prob_eq_one hWm).2 ((PMF.toMeasure_apply_eq_one_iff μ hWm).2 hW)
  have hmono : Monotone (fun B => W B ∩ A) := fun B C h => Set.inter_subset_inter_left A (hm h)
  have h := tendsto_measure_iUnion_atTop (μ := μ.toMeasure) hmono
  rw [← Set.iUnion_inter, μ.toMeasure.measure_inter_eq_of_ae hae] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top μ.toMeasure A)).comp h

private theorem scaled_cutoff_det_tendsto (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (p : Polynomial ℝ) (hp : p.eval 0 = 1)
    (n d Q : ℕ) (hlo : 2*n+1 ≤ d) (hhi : d ≤ 2*n+2) (hQ : d ≤ Q)
    {k : ℕ} (z : Fin k → Fin d × ℕ) :
    Tendsto (fun B =>
      (Matrix.of fun i j : Fin k => cutoffKernel E t p n d B Q (z i) (z j)).det *
        ((finiteGram E t p n d B Q).det / PackedPolynomial.scalar E.rates (n+1))) atTop
      (𝓝 (Matrix.of fun i j : Fin k => prefixKernel E t p n d (z i) (z j)).det) := by
  have hdet := cutoffKernel_det_tendsto E t ht p (by rw [hp]; exact one_ne_zero) n d Q hlo hhi hQ z
  have hgram := (finiteGram_det_tendsto E t ht p n d Q hlo hhi hQ).div_const
    (PackedPolynomial.scalar E.rates (n+1))
  rw [hp, one_pow, mul_one, div_self (PackedSpectralLaw.scalar_ne_zero E (n+1))] at hgram
  simpa only [mul_one] using hdet.mul hgram

variable (E : BoundedPaths.Environment) (hA : AdmissibleRates E.rates)
  (P : CoherentFactorLaw.Parameters E.rates)

private theorem original_window_eq_scaled_det (n B Q : ℕ) (hQ : 2*n+1 ≤ Q)
    {k : ℕ} (z : Fin k → Fin (2*n+1) × ℕ) (hz : Function.Injective z)
    (hB : ∀ i, (z i).2 < B)
    (hZ : (finiteGram E P.time (CoherentFactorLaw.factorPolynomial P.factors)
      n (2*n+1) B Q).det ≠ 0) :
    ((CoherentFactorLaw.original E.halfLine hA (BoundedSpectralMeasure.specification E) P n).toMeasure).real
      ((originalWindow E B n : Set (State (2*n+1))) ∩ inclusionEventNat z) =
    (Matrix.of fun i j : Fin k => cutoffKernel E P.time (CoherentFactorLaw.factorPolynomial P.factors)
      n (2*n+1) B Q (z i) (z j)).det *
      ((finiteGram E P.time (CoherentFactorLaw.factorPolynomial P.factors) n (2*n+1) B Q).det /
        PackedPolynomial.scalar E.rates (n+1)) := by
  have h := finite_event_eq_scaled_det E P.time (CoherentFactorLaw.factorPolynomial P.factors) n
    (2*n+1) B Q (CoherentFactorLaw.original E.halfLine hA (BoundedSpectralMeasure.specification E) P n)
    (originalStateMap E B n) (originalStateMap_injective E B n) (encodeOriginal B Q n hQ)
    (encodeOriginal_injective B Q n hQ)
    (encodeOriginal_surjective_on_weight E.rates B Q n hQ)
    (encodedOriginal_atom_real E hA P n B Q hQ) (boundedPoints z hB)
    (boundedPoints_injective z hz hB) (fun x i => encodeOriginal_occupied E B Q n hQ x (boundedPoints z hB i)) hZ
  simp_rw [cutoffKernel, dite_eq_left (hB _)]
  simpa only [originalWindow, boundedPoints, inclusionEventNat, inclusionEvent] using h

private theorem dual_window_eq_scaled_det (n B Q : ℕ) (hQ : 2*n+2 ≤ Q)
    {k : ℕ} (z : Fin k → Fin (2*n+2) × ℕ) (hz : Function.Injective z)
    (hB : ∀ i, (z i).2 < B)
    (hZ : (finiteGram E P.time (CoherentFactorLaw.factorPolynomial P.factors)
      n (2*n+2) B Q).det ≠ 0) :
    ((CoherentFactorLaw.dual E.halfLine hA (BoundedSpectralMeasure.specification E) P n).toMeasure).real
      ((dualWindow E B n : Set (State (2*n+2))) ∩ inclusionEventNat z) =
    (Matrix.of fun i j : Fin k => cutoffKernel E P.time (CoherentFactorLaw.factorPolynomial P.factors)
      n (2*n+2) B Q (z i) (z j)).det *
      ((finiteGram E P.time (CoherentFactorLaw.factorPolynomial P.factors) n (2*n+2) B Q).det /
        PackedPolynomial.scalar E.rates (n+1)) := by
  have h := finite_event_eq_scaled_det E P.time (CoherentFactorLaw.factorPolynomial P.factors) n
    (2*n+2) B Q (CoherentFactorLaw.dual E.halfLine hA (BoundedSpectralMeasure.specification E) P n)
    (dualStateMap E B n) (dualStateMap_injective E B n) (encodeDual B Q n hQ)
    (encodeDual_injective B Q n hQ)
    (encodeDual_surjective_on_weight E.rates B Q n hQ)
    (encodedDual_atom_real E hA P n B Q hQ) (boundedPoints z hB)
    (boundedPoints_injective z hz hB) (fun x i => encodeDual_occupied E B Q n hQ x (boundedPoints z hB i)) hZ
  simp_rw [cutoffKernel, dite_eq_left (hB _)]
  simpa only [dualWindow, boundedPoints, inclusionEventNat, inclusionEvent] using h

/-- Exact determinantal mixed-site probabilities for the actual original-top
factor Gibbs law on every fixed physical prefix. -/
theorem original_correlations (n : ℕ) {k : ℕ} (z : Fin k → Fin (2*n+1) × ℕ)
    (hz : Function.Injective z) :
    ((CoherentFactorLaw.original E.halfLine hA (BoundedSpectralMeasure.specification E) P n).toMeasure).real
      (inclusionEventNat z) =
      (Matrix.of fun i j : Fin k => prefixKernel E P.time (CoherentFactorLaw.factorPolynomial P.factors)
        n (2*n+1) (z i) (z j)).det := by
  let p := CoherentFactorLaw.factorPolynomial P.factors
  have hp : p.eval 0 = 1 := CoherentFactorLaw.eval_zero_factorPolynomial P.factors
  let μ := CoherentFactorLaw.original E.halfLine hA (BoundedSpectralMeasure.specification E) P n
  have hW : μ.support ⊆ ⋃ B, (originalWindow E B n : Set (State (2*n+1))) := by
    intro a ha
    exact admissible_mem_iUnion_originalWindow E n a
      (GibbsState.originalStateLaw_support_admissible hA.1 E.halfLine n _ a ha)
  apply tendsto_nhds_unique _
    (scaled_cutoff_det_tendsto E P.time P.time_nonneg p hp n (2*n+1) (2*n+1) le_rfl (by omega) le_rfl z)
  apply Filter.Tendsto.congr' _ (window_event_tendsto μ _ (originalWindow_mono E n) hW (inclusionEventNat z))
  filter_upwards [eventually_sites_bounded z,
    eventually_finiteGram_det_ne_zero E P.time P.time_nonneg p (by rw [hp]; exact one_ne_zero)
      n (2*n+1) (2*n+1) le_rfl (by omega) le_rfl] with B hB hZ
  exact original_window_eq_scaled_det E hA P n B (2*n+1) le_rfl z hz hB hZ

/-- Exact determinantal mixed-site probabilities with a dual top row. -/
theorem dual_correlations (n : ℕ) {k : ℕ} (z : Fin k → Fin (2*n+2) × ℕ)
    (hz : Function.Injective z) :
    ((CoherentFactorLaw.dual E.halfLine hA (BoundedSpectralMeasure.specification E) P n).toMeasure).real
      (inclusionEventNat z) =
      (Matrix.of fun i j : Fin k => prefixKernel E P.time (CoherentFactorLaw.factorPolynomial P.factors)
        n (2*n+2) (z i) (z j)).det := by
  let p := CoherentFactorLaw.factorPolynomial P.factors
  have hp : p.eval 0 = 1 := CoherentFactorLaw.eval_zero_factorPolynomial P.factors
  let μ := CoherentFactorLaw.dual E.halfLine hA (BoundedSpectralMeasure.specification E) P n
  have hW : μ.support ⊆ ⋃ B, (dualWindow E B n : Set (State (2*n+2))) := by
    intro a ha
    exact admissible_mem_iUnion_dualWindow E n a
      (GibbsState.dualStateLaw_support_admissible hA.1 E.halfLine n _ a ha)
  apply tendsto_nhds_unique _
    (scaled_cutoff_det_tendsto E P.time P.time_nonneg p hp n (2*n+2) (2*n+2) (by omega) le_rfl le_rfl z)
  apply Filter.Tendsto.congr' _ (window_event_tendsto μ _ (dualWindow_mono E n) hW (inclusionEventNat z))
  filter_upwards [eventually_sites_bounded z,
    eventually_finiteGram_det_ne_zero E P.time P.time_nonneg p (by rw [hp]; exact one_ne_zero)
      n (2*n+2) (2*n+2) (by omega) le_rfl le_rfl] with B hB hZ
  exact dual_window_eq_scaled_det E hA P n B (2*n+2) le_rfl z hz hB hZ

end KM.PolynomialMultiplierTransfers
