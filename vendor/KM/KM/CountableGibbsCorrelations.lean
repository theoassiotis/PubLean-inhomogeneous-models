module

public import KM.GibbsWindowExhaustion
public import KM.MultilevelCanonicalGibbs

/-! Actual packed-process inclusion probabilities are limits of determinants
of the actual finite-window inverse-Gram kernels. Kernels are extended by
zero outside their finite physical site windows. No entrywise kernel limit
or identification with the source contour kernel is asserted or assumed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
namespace KM.CountableGibbsCorrelations
open FiniteAlternatingEnsemble FiniteGibbsCorrelations GibbsWindowExhaustion

/-- The actual finite inverse-Gram original kernel, zero outside its physical
site cutoff. Virtual sites are never inserted as observation points. -/
def originalCutoffKernel (E : BoundedPaths.Environment) (t : ℝ) (B Q n : ℕ)
    (z w : Fin (2 * n + 1) × ℕ) : ℝ :=
  if hz : z.2 < B then if hw : w.2 < B then
    originalKernel E t B Q n (realTestPoint (Q := Q) (z.1, ⟨z.2, hz⟩))
      (realTestPoint (Q := Q) (w.1, ⟨w.2, hw⟩)) else 0 else 0

/-- The actual finite inverse-Gram dual kernel, with the same physical
zero-extension convention. -/
def dualCutoffKernel (E : BoundedPaths.Environment) (t : ℝ) (B Q n : ℕ)
    (z w : Fin (2 * n + 2) × ℕ) : ℝ :=
  if hz : z.2 < B then if hw : w.2 < B then
    dualKernel E t B Q n (realTestPoint (Q := Q) (z.1, ⟨z.2, hz⟩))
      (realTestPoint (Q := Q) (w.1, ⟨w.2, hw⟩)) else 0 else 0

/-- Literal occupancy event on a finite square, with actual row-size bounds. -/
def inclusionEventNat {d k : ℕ} (z : Fin k → Fin d × ℕ) : Set (State d) :=
  {a | ∀ i, stateOccupied a ((z i).1.val, (z i).2)}

def boundedPoints {d k B : ℕ} (z : Fin k → Fin d × ℕ) (hB : ∀ i, (z i).2 < B) :
    Fin k → Fin d × Fin B := fun i => ((z i).1, ⟨(z i).2, hB i⟩)

theorem boundedPoints_injective {d k B : ℕ} (z : Fin k → Fin d × ℕ)
    (hz : Function.Injective z) (hB : ∀ i, (z i).2 < B) :
    Function.Injective (boundedPoints z hB) := by
  intro i j h
  apply hz
  exact congrArg (fun p : Fin d × Fin B => (p.1, p.2.val)) h

theorem eventually_sites_bounded {d k : ℕ} (z : Fin k → Fin d × ℕ) :
    ∀ᶠ B in atTop, ∀ i, (z i).2 < B := by
  filter_upwards [eventually_ge_atTop (Finset.univ.sup (fun i => (z i).2) + 1)] with B hB i
  have hi := Finset.le_sup (s := Finset.univ) (f := fun i => (z i).2) (Finset.mem_univ i)
  omega

theorem originalCutoffKernel_bounded (E : BoundedPaths.Environment) (t : ℝ) (B Q n : ℕ)
    (z w : Fin (2 * n + 1) × ℕ) (hz : z.2 < B) (hw : w.2 < B) :
    originalCutoffKernel E t B Q n z w =
      originalKernel E t B Q n (realTestPoint (Q := Q) (z.1, ⟨z.2, hz⟩))
        (realTestPoint (Q := Q) (w.1, ⟨w.2, hw⟩)) := by
  simp [originalCutoffKernel, hz, hw]

theorem dualCutoffKernel_bounded (E : BoundedPaths.Environment) (t : ℝ) (B Q n : ℕ)
    (z w : Fin (2 * n + 2) × ℕ) (hz : z.2 < B) (hw : w.2 < B) :
    dualCutoffKernel E t B Q n z w =
      dualKernel E t B Q n (realTestPoint (Q := Q) (z.1, ⟨z.2, hz⟩))
        (realTestPoint (Q := Q) (w.1, ⟨w.2, hw⟩)) := by
  simp [dualCutoffKernel, hz, hw]

theorem original_determinant_eq_conditioned (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B Q : ℕ) (hQ : 2 * n + 1 ≤ Q)
    (hpos : 0 < originalWindowMass E n t ht B) {k : ℕ}
    (z : Fin k → Fin (2 * n + 1) × ℕ) (hz : Function.Injective z)
    (hB : ∀ i, (z i).2 < B) :
    (Matrix.of fun i j : Fin k => originalCutoffKernel E t B Q n (z i) (z j)).det =
      originalConditionedMass E n t ht (inclusionEventNat z) B := by
  have h := original_window_correlations E n t ht B Q hQ hpos (boundedPoints z hB)
    (boundedPoints_injective z hz hB)
  rw [← originalWindowMass_eq_probability E n t ht B] at h
  simp_rw [originalCutoffKernel_bounded E t B Q n _ _ (hB _) (hB _)]
  simpa only [boundedPoints, inclusionEvent, inclusionEventNat, originalConditionedMass,
    CanonicalGibbsLaw.originalMeasure, Measure.real, Set.inter_comm] using h.symm

theorem dual_determinant_eq_conditioned (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (B Q : ℕ) (hQ : 2 * n + 2 ≤ Q)
    (hpos : 0 < dualWindowMass E n t ht B) {k : ℕ}
    (z : Fin k → Fin (2 * n + 2) × ℕ) (hz : Function.Injective z)
    (hB : ∀ i, (z i).2 < B) :
    (Matrix.of fun i j : Fin k => dualCutoffKernel E t B Q n (z i) (z j)).det =
      dualConditionedMass E n t ht (inclusionEventNat z) B := by
  have h := dual_window_correlations E n t ht B Q hQ hpos (boundedPoints z hB)
    (boundedPoints_injective z hz hB)
  rw [← dualWindowMass_eq_probability E n t ht B] at h
  simp_rw [dualCutoffKernel_bounded E t B Q n _ _ (hB _) (hB _)]
  simpa only [boundedPoints, inclusionEvent, inclusionEventNat, dualConditionedMass,
    CanonicalGibbsLaw.dualMeasure, Measure.real, Set.inter_comm] using h.symm

/-- Original canonical inclusion probabilities are actual finite inverse-Gram
determinant limits. Only the numerical padding size Q is fixed. -/
theorem original_determinants_tendsto (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (Q : ℕ) (hQ : 2 * n + 1 ≤ Q) {k : ℕ}
    (z : Fin k → Fin (2 * n + 1) × ℕ) (hz : Function.Injective z) :
    Tendsto (fun B => (Matrix.of fun i j : Fin k =>
      originalCutoffKernel E t B Q n (z i) (z j)).det) atTop
        (𝓝 ((CanonicalGibbsLaw.originalMeasure E n t ht).real (inclusionEventNat z))) := by
  apply Filter.Tendsto.congr' _ (originalConditionedMass_tendsto E n t ht (inclusionEventNat z))
  filter_upwards [eventually_originalWindowMass_pos E n t ht, eventually_sites_bounded z]
    with B hpos hB
  exact (original_determinant_eq_conditioned E n t ht B Q hQ hpos z hz hB).symm

/-- Dual canonical inclusion probabilities are actual finite inverse-Gram
determinant limits, including the killed-dual top and reflecting array wall. -/
theorem dual_determinants_tendsto (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (Q : ℕ) (hQ : 2 * n + 2 ≤ Q) {k : ℕ}
    (z : Fin k → Fin (2 * n + 2) × ℕ) (hz : Function.Injective z) :
    Tendsto (fun B => (Matrix.of fun i j : Fin k =>
      dualCutoffKernel E t B Q n (z i) (z j)).det) atTop
        (𝓝 ((CanonicalGibbsLaw.dualMeasure E n t ht).real (inclusionEventNat z))) := by
  apply Filter.Tendsto.congr' _ (dualConditionedMass_tendsto E n t ht (inclusionEventNat z))
  filter_upwards [eventually_dualWindowMass_pos E n t ht, eventually_sites_bounded z]
    with B hpos hB
  exact (dual_determinant_eq_conditioned E n t ht B Q hQ hpos z hz hB).symm

@[simp] theorem ofHeight_height (l : ℕ) : (Level.ofHeight l).height = l := by
  unfold Level.ofHeight
  by_cases hp : l % 2 = 0
  · simp only [hp, ite_true, Level.height]
    omega
  · simp only [hp, ite_false, Level.height]
    omega

@[simp] theorem ofHeight_second (l : ℕ) : (Level.ofHeight l).second = rowSize l := by
  unfold Level.ofHeight
  split_ifs <;> rfl

                                                                                
def sourcePoint {d : ℕ} (z : Fin d × ℕ) : Point := (Level.ofHeight z.1.val, z.2)

theorem sourcePoint_injective (d : ℕ) : Function.Injective (@sourcePoint d) := by
  intro z w h
  apply Prod.ext
  · apply Fin.ext
    have he := congrArg (fun p : Point => p.1.height) h
    simpa only [sourcePoint, ofHeight_height] using he
  · exact congrArg (fun p : Point => p.2) h

/-- Literal occupied-point inclusion event of the actual infinite array. -/
def infiniteInclusionEvent {d k : ℕ} (z : Fin k → Fin d × ℕ) : Set InfiniteState :=
  {a | ∀ i, Occupied a (sourcePoint (z i))}

theorem stateOccupied_restrictArray {d : ℕ} (a : InfiniteState) (z : Fin d × ℕ) :
    stateOccupied (restrictArray d a) (z.1.val, z.2) ↔ Occupied a (sourcePoint z) := by
  simp only [stateOccupied, z.1.isLt, true_and, Occupied, sourcePoint,
    ofHeight_height, ofHeight_second]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.val, i.isLt, ?_⟩
    have hid : i.val < d := lt_of_lt_of_le i.isLt (BoundedAlternating.rowSize_le_depth z.1.isLt)
    simpa [entry, restrictArray, z.1.isLt, hid] using hi
  · rintro ⟨i, hi, he⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    have hid : i < d := lt_of_lt_of_le hi (BoundedAlternating.rowSize_le_depth z.1.isLt)
    simpa [entry, restrictArray, z.1.isLt, hid] using he

theorem restriction_preimage_inclusion {d k : ℕ} (z : Fin k → Fin d × ℕ) :
    (restrictArray d) ⁻¹' inclusionEventNat z = infiniteInclusionEvent z := by
  ext a
  simp only [Set.mem_preimage, inclusionEventNat, infiniteInclusionEvent, Set.mem_ofPred_eq]
  exact forall_congr' fun i => stateOccupied_restrictArray a (z i)

/-- Full measure equality, supplied by the actual all-depth cylinder laws. -/
theorem original_restriction_measure (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    (InfiniteAlternating.fixedTimeLaw E t).map (restrictArray (2 * n + 1)) =
      CanonicalGibbsLaw.originalMeasure E n t ht := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (InfiniteArrayDecode.measurable_restrictArray _) (measurableSet_singleton a)]
  change InfiniteAlternating.fixedTimeLaw E t {b | restrictArray (2 * n + 1) b = a} =
    (CanonicalGibbsLaw.original E n t ht).toMeasure {a}
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  exact MultilevelCanonicalGibbs.infinite_original_marginal E n t ht a

theorem dual_restriction_measure (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    (InfiniteAlternating.fixedTimeLaw E t).map (restrictArray (2 * n + 2)) =
      CanonicalGibbsLaw.dualMeasure E n t ht := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (InfiniteArrayDecode.measurable_restrictArray _) (measurableSet_singleton a)]
  change InfiniteAlternating.fixedTimeLaw E t {b | restrictArray (2 * n + 2) b = a} =
    (CanonicalGibbsLaw.dual E n t ht).toMeasure {a}
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  exact MultilevelCanonicalGibbs.infinite_dual_marginal E n t ht a

theorem infinite_original_inclusion (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) {k : ℕ} (z : Fin k → Fin (2 * n + 1) × ℕ) :
    (InfiniteAlternating.fixedTimeLaw E t).real (infiniteInclusionEvent z) =
      (CanonicalGibbsLaw.originalMeasure E n t ht).real (inclusionEventNat z) := by
  have h := congrArg (fun μ : Measure (State (2 * n + 1)) => μ.real (inclusionEventNat z))
    (original_restriction_measure E n t ht)
  rw [Measure.real, Measure.map_apply (InfiniteArrayDecode.measurable_restrictArray _)
    (Set.to_countable _).measurableSet, restriction_preimage_inclusion] at h
  exact h

theorem infinite_dual_inclusion (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) {k : ℕ} (z : Fin k → Fin (2 * n + 2) × ℕ) :
    (InfiniteAlternating.fixedTimeLaw E t).real (infiniteInclusionEvent z) =
      (CanonicalGibbsLaw.dualMeasure E n t ht).real (inclusionEventNat z) := by
  have h := congrArg (fun μ : Measure (State (2 * n + 2)) => μ.real (inclusionEventNat z))
    (dual_restriction_measure E n t ht)
  rw [Measure.real, Measure.map_apply (InfiniteArrayDecode.measurable_restrictArray _)
    (Set.to_countable _).measurableSet, restriction_preimage_inclusion] at h
  exact h

/-- Actual odd-depth infinite packed-process correlations are limits of the
actual finite-window inverse-Gram determinants, at arbitrary finite sets of
physical observation points. No entrywise kernel-limit premise occurs. -/
theorem original_process_correlations (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (Q : ℕ) (hQ : 2 * n + 1 ≤ Q) {k : ℕ}
    (z : Fin k → Fin (2 * n + 1) × ℕ) (hz : Function.Injective z) :
    Tendsto (fun B => (Matrix.of fun i j : Fin k =>
      originalCutoffKernel E t B Q n (z i) (z j)).det) atTop
        (𝓝 ((InfiniteAlternating.fixedTimeLaw E t).real (infiniteInclusionEvent z))) := by
  rw [infinite_original_inclusion E n t ht]
  exact original_determinants_tendsto E n t ht Q hQ z hz

/-- Actual even-depth infinite packed-process correlations, including the
actual dual top row, are the corresponding finite-window determinant limit. -/
theorem dual_process_correlations (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (Q : ℕ) (hQ : 2 * n + 2 ≤ Q) {k : ℕ}
    (z : Fin k → Fin (2 * n + 2) × ℕ) (hz : Function.Injective z) :
    Tendsto (fun B => (Matrix.of fun i j : Fin k =>
      dualCutoffKernel E t B Q n (z i) (z j)).det) atTop
        (𝓝 ((InfiniteAlternating.fixedTimeLaw E t).real (infiniteInclusionEvent z))) := by
  rw [infinite_dual_inclusion E n t ht]
  exact dual_determinants_tendsto E n t ht Q hQ z hz

#print axioms original_determinants_tendsto
#print axioms dual_determinants_tendsto
#print axioms original_restriction_measure
#print axioms dual_restriction_measure
#print axioms original_process_correlations
#print axioms dual_process_correlations

end KM.CountableGibbsCorrelations
