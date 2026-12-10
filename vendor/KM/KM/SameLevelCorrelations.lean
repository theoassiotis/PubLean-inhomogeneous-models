module

public import KM.SameLevelKernel
public import KM.TaylorCoefficientDeterminant
public import DetStructures.EynardMehta.Correlations
public import KM.CountableGibbsCorrelations
public import DetStructures.EynardMehta.FiniteBiorthogonal
public import DetStructures.EynardMehta.TestPoints

                                                                      
                                                
                                                                           
                                                                            
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Polynomial
open scoped BigOperators ENNReal Topology
namespace KM.SameLevelCorrelations
open FiniteAlternatingEnsemble SpectralCoefficients FiniteSpectralGram

/-- Actual finite Gram-corrected coefficient family. -/
def leftFamily (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ) (N B : ℕ) :
    Matrix (Fin N) (Fin B) ℝ := fun j x => correctedDual E dual t N B j x.val

/-- Actual monomial spectral moments, with physical sites as rows. -/
def rightFamily (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ) (N B : ℕ) :
    Matrix (Fin B) (Fin N) ℝ := fun x j => moment E dual t (X ^ j.val) x.val

theorem families_biorthogonal (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ)
    (N B : ℕ) (hB : (gram E dual t N B).det ≠ 0) :
    leftFamily E dual t N B * rightFamily E dual t N B = 1 := by
  ext j b
  change (∑ x : Fin B, correctedDual E dual t N B j x.val *
    moment E dual t (X ^ b.val) x.val) = if j = b then 1 else 0
  have h := correctedDual_biorthogonal E dual t N B hB j b
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa only [mul_comm] using h

@[simp] theorem family_kernel (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ)
    (N B : ℕ) (x y : Fin B) :
    DetStructures.EynardMehta.kernel (leftFamily E dual t N B) (rightFamily E dual t N B) x y =
      FiniteSpectralGram.kernel E dual t N B x.val y.val := rfl

/-- Genuine finite top-row window, consisting of actual strict physical rows. -/
def topWindow (E : BoundedPaths.Environment) (B n : ℕ) : Finset (Chamber E.rates.lattice (n + 1)) :=
  Finset.univ.image (realChamber E.rates E.halfLine (m := n + 1) (B := B))

def topMeasure (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Measure (Chamber E.rates.lattice (n + 1)) := (CanonicalGibbsLaw.top E dual n t ht).toMeasure

instance topMeasure_probability (E : BoundedPaths.Environment) (dual : Bool)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : IsProbabilityMeasure (topMeasure E dual n t ht) := by
  unfold topMeasure
  infer_instance

theorem topWindow_mono (E : BoundedPaths.Environment) (n : ℕ) :
    Monotone (fun B => (topWindow E B n : Set (Chamber E.rates.lattice (n + 1)))) := by
  intro B C h x hx
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
  apply Finset.mem_image.mpr
  refine ⟨GibbsWindowExhaustion.enlargeRow h p, Finset.mem_univ _, ?_⟩
  exact GibbsWindowExhaustion.realChamber_enlargeRow E.rates E.halfLine h p

theorem iUnion_topWindow (E : BoundedPaths.Environment) (n : ℕ) :
    (⋃ B, (topWindow E B n : Set (Chamber E.rates.lattice (n + 1)))) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
  obtain ⟨B, y, hy⟩ := GibbsWindowExhaustion.exists_realChamber_preimage E.rates E.halfLine x
  exact ⟨B, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hy⟩⟩

theorem topWindow_mass_tendsto_one (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun B => (topMeasure E dual n t ht).real (topWindow E B n)) atTop (𝓝 1) := by
  have h := tendsto_measure_iUnion_atTop (μ := topMeasure E dual n t ht) (topWindow_mono E n)
  rw [iUnion_topWindow, measure_univ] at h
  simpa only [Measure.real, ENNReal.toReal_one, Function.comp_def] using
    (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).comp h

def topConditionedMass (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (A : Set (Chamber E.rates.lattice (n + 1))) (B : ℕ) : ℝ :=
  (topMeasure E dual n t ht).real (A ∩ (topWindow E B n : Set _)) /
    (topMeasure E dual n t ht).real (topWindow E B n)

theorem topConditionedMass_tendsto (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (A : Set (Chamber E.rates.lattice (n + 1))) :
    Tendsto (topConditionedMass E dual n t ht A) atTop (𝓝 ((topMeasure E dual n t ht).real A)) := by
  have hm : Monotone (fun B => A ∩ (topWindow E B n : Set _)) :=
    fun B C h x hx => ⟨hx.1, topWindow_mono E n h hx.2⟩
  have h := tendsto_measure_iUnion_atTop (μ := topMeasure E dual n t ht) hm
  rw [← Set.inter_iUnion, iUnion_topWindow, Set.inter_univ] at h
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top _ A)).comp h
  have hd := hreal.div (topWindow_mass_tendsto_one E dual n t ht) one_ne_zero
  simp only [Function.comp_def, div_one] at hd
  convert hd using 1 <;> rfl

def rowInclusionEvent (E : BoundedPaths.Environment) (n : ℕ) {k : ℕ} (z : Fin k → ℕ) :
    Set (Chamber E.rates.lattice (n + 1)) :=
  {x | ∀ j, ∃ i, (x.val i).val.toNat = z j}

theorem top_mass_spectral (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (y : Chamber E.rates.lattice (n + 1)) :
    (CanonicalGibbsLaw.top E dual n t ht y).toReal =
      PackedSpectralLaw.spectralRow E dual (BoundedSpectralMeasure.activeMeasure E dual) n t y := by
  rw [CanonicalGibbsLaw.top, PackedSpectralLaw.spectralPMF_apply,
    ENNReal.toReal_ofReal ((PackedSpectralLaw.spectralRow_countingProbability E dual
      (BoundedSpectralMeasure.active_specification E dual)
      (BoundedSpectralMeasure.isCompact_support_activeMeasure E dual) n t ht).1 y)]

theorem family_weight_eq_top_mass (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B : ℕ) (c : FiniteRow (n + 1) B) :
    DetStructures.EynardMehta.weight (leftFamily E dual t (n + 1) B)
      (rightFamily E dual t (n + 1) B) c =
      (CanonicalGibbsLaw.top E dual n t ht (realChamber E.rates E.halfLine c)).toReal /
        (gram E dual t (n + 1) B).det := by
  let ν : Fin (n + 1) → ℕ := fun i => (c.val i).val
  have hA : (leftFamily E dual t (n + 1) B).submatrix id c.val =
      (gram E dual t (n + 1) B)⁻¹ * Matrix.of
        (fun j i : Fin (n + 1) => dualCoeff E dual t j.val (ν i)) := by
    ext j i
    rfl
  have hB : (rightFamily E dual t (n + 1) B).submatrix c.val id =
      (PackedSpectralLaw.momentMatrix E dual (BoundedSpectralMeasure.activeMeasure E dual) t ν).transpose := by
    ext i j
    simp only [rightFamily, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply,
      PackedSpectralLaw.momentMatrix, moment, Polynomial.eval_pow, Polynomial.eval_X, Matrix.of_apply]
    rfl
  rw [DetStructures.EynardMehta.weight, hA, hB, Matrix.det_mul, Matrix.det_transpose,
    TaylorCoefficientDeterminant.det_dualCoeff_eq_coefficientDet,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv', top_mass_spectral,
    PackedSpectralLaw.spectralRow_eq_coefficientDet]
  change _ = (Matrix.of fun i j : Fin (n + 1) => (Q E.rates dual (ν i)).coeff j.val).det *
    (PackedSpectralLaw.momentMatrix E dual (BoundedSpectralMeasure.activeMeasure E dual) t ν).det /
      (gram E dual t (n + 1) B).det
  ring

theorem family_weight_nonneg (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B : ℕ) (hB : 0 < (gram E dual t (n + 1) B).det)
    (c : FiniteRow (n + 1) B) :
    0 ≤ DetStructures.EynardMehta.weight (leftFamily E dual t (n + 1) B)
      (rightFamily E dual t (n + 1) B) c := by
  rw [family_weight_eq_top_mass E dual n t ht B c]
  exact div_nonneg ENNReal.toReal_nonneg hB.le

theorem finite_biorthogonal_dpp (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B : ℕ) (hB : 0 < (gram E dual t (n + 1) B).det) :
    DetStructures.CountingProbability
      (DetStructures.EynardMehta.weight (leftFamily E dual t (n + 1) B) (rightFamily E dual t (n + 1) B)) ∧
    ∀ s : Finset (Fin B),
      (∑' c : FiniteRow (n + 1) B, if s ⊆ DetStructures.EynardMehta.occupied c then
        DetStructures.EynardMehta.weight (leftFamily E dual t (n + 1) B) (rightFamily E dual t (n + 1) B) c
        else 0) = DetStructures.EynardMehta.principalMinor
          (DetStructures.EynardMehta.kernel (leftFamily E dual t (n + 1) B) (rightFamily E dual t (n + 1) B)) s :=
  DetStructures.EynardMehta.finite_biorthogonal_dpp _ _ (families_biorthogonal E dual t _ _ hB.ne')
    (family_weight_nonneg E dual n t ht B hB)

private theorem pmf_image_event_toReal {α β : Type*} [Fintype α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [DecidableEq β] (μ : PMF β) (f : α → β)
    (hf : Function.Injective f) (A : Set β) :
    (μ.toMeasure (A ∩ (Finset.univ.image f : Set β))).toReal =
      ∑ a : α, if f a ∈ A then (μ (f a)).toReal else 0 := by
  have he : A ∩ (Finset.univ.image f : Set β) =
      ((Finset.univ.image f).filter fun b => b ∈ A : Set β) := by ext b; simp [and_comm]
  rw [he, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum (fun b _ => μ.apply_ne_top b), Finset.sum_filter,
    Finset.sum_image hf.injOn]

theorem topWindow_mass_sum (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B : ℕ) :
    (topMeasure E dual n t ht).real (topWindow E B n) =
      ∑ c : FiniteRow (n + 1) B,
        (CanonicalGibbsLaw.top E dual n t ht (realChamber E.rates E.halfLine c)).toReal := by
  rw [topMeasure, Measure.real, topWindow, PMF.toMeasure_apply_finset,
    Finset.sum_image (FiniteGibbsCorrelations.realChamber_injective E.rates E.halfLine (n+1) B).injOn,
    ENNReal.toReal_sum (fun c _ => PMF.apply_ne_top _ _)]

theorem gram_det_eq_topWindow_mass (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B : ℕ) (hB : 0 < (gram E dual t (n+1) B).det) :
    (gram E dual t (n+1) B).det = (topMeasure E dual n t ht).real (topWindow E B n) := by
  have h := (finite_biorthogonal_dpp E dual n t ht B hB).1.2.2
  rw [tsum_fintype] at h
  simp_rw [family_weight_eq_top_mass E dual n t ht B] at h
  rw [← Finset.sum_div, ← topWindow_mass_sum E dual n t ht B] at h
  exact ((div_eq_one_iff_eq hB.ne').mp h).symm

@[simp] theorem realChamber_site (E : BoundedPaths.Environment) {m B : ℕ}
    (c : FiniteRow m B) (i : Fin m) :
    ((realChamber E.rates E.halfLine c).val i).val.toNat = (c.val i).val := by
  simp [realChamber, HalfLineChambers.sourceOrdered, HalfLineChambers.natSite]

theorem finite_occupancy_iff (E : BoundedPaths.Environment) (n B : ℕ) {k : ℕ}
    (z : Fin k → Fin B) (c : FiniteRow (n+1) B) :
    Finset.univ.image z ⊆ DetStructures.EynardMehta.occupied c ↔
      realChamber E.rates E.halfLine c ∈ rowInclusionEvent E n (fun i => (z i).val) := by
  simp only [Finset.image_subset_iff, Finset.mem_univ, forall_const,
    DetStructures.EynardMehta.occupied, Finset.mem_image, true_and,
    rowInclusionEvent, Set.mem_ofPred_eq, realChamber_site]
  constructor
  · intro h j
    obtain ⟨i, hi⟩ := h j
    exact ⟨i, congrArg Fin.val hi⟩
  · intro h j
    obtain ⟨i, hi⟩ := h j
    exact ⟨i, Fin.ext hi⟩

theorem finite_top_correlations (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B : ℕ) (hB : 0 < (gram E dual t (n+1) B).det)
    {k : ℕ} (z : Fin k → Fin B) (hz : Function.Injective z) :
    topConditionedMass E dual n t ht (rowInclusionEvent E n (fun i => (z i).val)) B =
      (Matrix.of fun i j : Fin k => FiniteSpectralGram.kernel E dual t (n+1) B
        (z i).val (z j).val).det := by
  have h := (finite_biorthogonal_dpp E dual n t ht B hB).2 (Finset.univ.image z)
  rw [DetStructures.EynardMehta.principalMinor_testPoints _ z hz, tsum_fintype] at h
  simp_rw [family_kernel, finite_occupancy_iff E n B z] at h
  rw [topConditionedMass, ← gram_det_eq_topWindow_mass E dual n t ht B hB, topMeasure, Measure.real, topWindow,
    pmf_image_event_toReal _ _
      (FiniteGibbsCorrelations.realChamber_injective E.rates E.halfLine (n+1) B),
    Finset.sum_div]
  convert h using 1
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> simp [family_weight_eq_top_mass E dual n t ht B]
  all_goals rfl

theorem window_determinants_tendsto (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) {k : ℕ} (z : Fin k → ℕ) (hz : Function.Injective z) :
    Tendsto (fun B => (Matrix.of fun i j : Fin k =>
      windowKernel E dual t (n+1) B (z i) (z j)).det) atTop
      (𝓝 ((topMeasure E dual n t ht).real (rowInclusionEvent E n z))) := by
  have hpos : ∀ᶠ B : ℕ in atTop, 0 < (gram E dual t (n+1) B).det :=
    (tendsto_det_gram E dual t ht (n+1)).eventually (eventually_gt_nhds zero_lt_one)
  have hsites : ∀ᶠ B : ℕ in atTop, ∀ i, z i < B :=
    eventually_all.2 (fun i => eventually_gt_atTop (z i))
  apply (tendsto_congr' (f₂ := topConditionedMass E dual n t ht (rowInclusionEvent E n z)) ?_).2
    (topConditionedMass_tendsto E dual n t ht _)
  filter_upwards [hpos, hsites] with B hB hzB
  let zB : Fin k → Fin B := fun i => ⟨z i, hzB i⟩
  have hzinj : Function.Injective zB := fun i j h => hz (congrArg Fin.val h)
  have h := finite_top_correlations E dual n t ht B hB zB hzinj
  have hk : (Matrix.of fun i j : Fin k => windowKernel E dual t (n+1) B (z i) (z j)) =
      Matrix.of (fun i j : Fin k => FiniteSpectralGram.kernel E dual t (n+1) B (zB i).val (zB j).val) := by
    ext i j
    simp [windowKernel, hzB i, hzB j, zB]
  rw [hk]
  exact h.symm

/-- The actual countable packed top-row law is determinantal with the
explicit finite-rank spectral kernel. -/
theorem top_correlations (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) {k : ℕ} (z : Fin k → ℕ) (hz : Function.Injective z) :
    (topMeasure E dual n t ht).real (rowInclusionEvent E n z) =
      (Matrix.of fun i j : Fin k => limitingKernel E dual t (n+1) (z i) (z j)).det := by
  have hm : Tendsto (fun B => Matrix.of fun i j : Fin k =>
      windowKernel E dual t (n+1) B (z i) (z j)) atTop
      (𝓝 (Matrix.of fun i j : Fin k => limitingKernel E dual t (n+1) (z i) (z j))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      tendsto_windowKernel E dual t ht (n+1) (z i) (z j)
  have hc : Continuous (fun A : Matrix (Fin k) (Fin k) ℝ => A.det) := continuous_id.matrix_det
  exact tendsto_nhds_unique (window_determinants_tendsto E dual n t ht z hz)
    (hc.continuousAt.tendsto.comp hm)

/-- Natural top coordinates of the actual canonical odd-depth array. -/
theorem original_top_inclusion (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) {k : ℕ} (z : Fin k → ℕ) :
    (CanonicalGibbsLaw.originalMeasure E n t ht).real
      {a | ∀ j, ∃ i, GibbsState.originalSquareTop n a i = z j} =
    (topMeasure E false n t ht).real (rowInclusionEvent E n z) := by
  let A : Set (Fin (n+1) → ℕ) := {y | ∀ j, ∃ i, y i = z j}
  have h := congrArg (fun p : PMF (Fin (n+1) → ℕ) => p.toMeasure.real A)
    (CanonicalGibbsLaw.original_map_top E n t ht)
  rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
    ← PMF.toMeasure_map _ _ (measurable_of_countable _)] at h
  simp only [Measure.real] at h
  rw [Measure.map_apply (measurable_of_countable _) (Set.to_countable A).measurableSet,
    Measure.map_apply (measurable_of_countable _) (Set.to_countable A).measurableSet] at h
  exact h

theorem dual_top_inclusion (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) {k : ℕ} (z : Fin k → ℕ) :
    (CanonicalGibbsLaw.dualMeasure E n t ht).real
      {a | ∀ j, ∃ i, GibbsState.dualSquareTop n a i = z j} =
    (topMeasure E true n t ht).real (rowInclusionEvent E n z) := by
  let A : Set (Fin (n+1) → ℕ) := {y | ∀ j, ∃ i, y i = z j}
  have h := congrArg (fun p : PMF (Fin (n+1) → ℕ) => p.toMeasure.real A)
    (CanonicalGibbsLaw.dual_map_top E n t ht)
  rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
    ← PMF.toMeasure_map _ _ (measurable_of_countable _)] at h
  simp only [Measure.real] at h
  rw [Measure.map_apply (measurable_of_countable _) (Set.to_countable A).measurableSet,
    Measure.map_apply (measurable_of_countable _) (Set.to_countable A).measurableSet] at h
  exact h

/-- Literal occupied-site event at one source level. -/
def sameLevelEvent (l : Level) {k : ℕ} (z : Fin k → ℕ) : Set InfiniteState :=
  {a | ∀ j, Occupied a (l, z j)}

theorem infinite_original_top_inclusion (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) {k : ℕ} (z : Fin k → ℕ) :
    (InfiniteAlternating.fixedTimeLaw E t).real (sameLevelEvent (.original n) z) =
      (topMeasure E false n t ht).real (rowInclusionEvent E n z) := by
  let p : Fin k → Fin (2*n+1) × ℕ := fun j => (⟨2*n, by omega⟩, z j)
  have h := CountableGibbsCorrelations.infinite_original_inclusion E n t ht p
  have hsource : CountableGibbsCorrelations.infiniteInclusionEvent p = sameLevelEvent (.original n) z := by
    have hl : Level.ofHeight (2*n) = .original n := by
      simp only [Level.ofHeight, ite_eq_left (by omega : (2*n)%2=0), show 2*n/2=n by omega]
    simp only [CountableGibbsCorrelations.infiniteInclusionEvent, sameLevelEvent,
      CountableGibbsCorrelations.sourcePoint, p, hl]
  have hfinite : CountableGibbsCorrelations.inclusionEventNat p =
      {a | ∀ j, ∃ i, GibbsState.originalSquareTop n a i = z j} := by
    ext a
    change (∀ j, 2*n < 2*n+1 ∧ ∃ i : Fin (rowSize (2*n)), entry a (2*n) i.val = z j) ↔
      ∀ j, ∃ i : Fin (n+1), entry a (2*n) i.val = z j
    rw [GibbsState.rowSize_even]
    simp
  rw [hsource, hfinite] at h
  exact h.trans (original_top_inclusion E n t ht z)

theorem infinite_dual_top_inclusion (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) {k : ℕ} (z : Fin k → ℕ) :
    (InfiniteAlternating.fixedTimeLaw E t).real (sameLevelEvent (.dual n) z) =
      (topMeasure E true n t ht).real (rowInclusionEvent E n z) := by
  let p : Fin k → Fin (2*n+2) × ℕ := fun j => (⟨2*n+1, by omega⟩, z j)
  have h := CountableGibbsCorrelations.infinite_dual_inclusion E n t ht p
  have hsource : CountableGibbsCorrelations.infiniteInclusionEvent p = sameLevelEvent (.dual n) z := by
    have hl : Level.ofHeight (2*n+1) = .dual n := by
      simp only [Level.ofHeight, ite_eq_right (by omega : (2*n+1)%2≠0), show (2*n+1)/2=n by omega]
    simp only [CountableGibbsCorrelations.infiniteInclusionEvent, sameLevelEvent,
      CountableGibbsCorrelations.sourcePoint, p, hl]
  have hfinite : CountableGibbsCorrelations.inclusionEventNat p =
      {a | ∀ j, ∃ i, GibbsState.dualSquareTop n a i = z j} := by
    ext a
    change (∀ j, 2*n+1 < 2*n+2 ∧ ∃ i : Fin (rowSize (2*n+1)), entry a (2*n+1) i.val = z j) ↔
      ∀ j, ∃ i : Fin (n+1), entry a (2*n+1) i.val = z j
    rw [GibbsState.rowSize_odd]
    simp
  rw [hsource, hfinite] at h
  exact h.trans (dual_top_inclusion E n t ht z)

/-- Actual infinite packed-process same-level correlations, original parity,
with the literal source contour kernel at every admissible radius. -/
theorem original_process_correlations (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r)
    {k : ℕ} (z : Fin k → ℕ) (hz : Function.Injective z) :
    ((InfiniteAlternating.fixedTimeLaw E t).real (sameLevelEvent (.original n) z) : ℂ) =
      (Matrix.of fun i j : Fin k => KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r
        (.original n, z i) (.original n, z j)).det := by
  rw [infinite_original_top_inclusion E n t ht z, top_correlations E false n t ht z hz]
  simp_rw [SameLevelKernel.kernel_original_eq_limitingKernel E n t _ _ hr]
  exact RingHom.map_det Complex.ofRealHom _

/-- Actual infinite packed-process same-level correlations, dual parity,
retaining the actual dual spectral density and any possible zero atom. -/
theorem dual_process_correlations (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r)
    {k : ℕ} (z : Fin k → ℕ) (hz : Function.Injective z) :
    ((InfiniteAlternating.fixedTimeLaw E t).real (sameLevelEvent (.dual n) z) : ℂ) =
      (Matrix.of fun i j : Fin k => KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r
        (.dual n, z i) (.dual n, z j)).det := by
  rw [infinite_dual_top_inclusion E n t ht z, top_correlations E true n t ht z hz]
  simp_rw [SameLevelKernel.kernel_dual_eq_limitingKernel E n t _ _ hr]
  exact RingHom.map_det Complex.ofRealHom _

/-- Every actual source level of the constructed infinite packed process is
a determinantal point process with the literal same-level source kernel.
The test sites are distinct; the empty test configuration is included. -/
theorem same_level_process_correlations (E : BoundedPaths.Environment) (l : Level)
    (t : ℝ) (ht : 0 ≤ t) {r : ℝ} (hr : GoodRadius (BoundedSpectralMeasure.measure E) r)
    {k : ℕ} (z : Fin k → ℕ) (hz : Function.Injective z) :
    ((InfiniteAlternating.fixedTimeLaw E t).real {a | ∀ j, Occupied a (l, z j)} : ℂ) =
      (Matrix.of fun i j : Fin k => KM.kernel E.rates (BoundedSpectralMeasure.measure E) t r
        (l, z i) (l, z j)).det := by
  cases l with
  | original n => exact original_process_correlations E n t ht hr z hz
  | dual n => exact dual_process_correlations E n t ht hr z hz

#print axioms families_biorthogonal
#print axioms family_weight_eq_top_mass
#print axioms finite_biorthogonal_dpp
#print axioms gram_det_eq_topWindow_mass
#print axioms finite_top_correlations
#print axioms window_determinants_tendsto
#print axioms top_correlations
#print axioms infinite_original_top_inclusion
#print axioms infinite_dual_top_inclusion
#print axioms original_process_correlations
#print axioms dual_process_correlations
#print axioms same_level_process_correlations
end KM.SameLevelCorrelations
