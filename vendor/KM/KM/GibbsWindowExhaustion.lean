module

public import KM.FiniteGibbsCorrelations
public import KM.FiniteWindowLimits

/-! Actual finite physical windows exhaust the canonical Gibbs laws. The
embedding uses the genuine finite ordered rows, rather than an assumed
window support or a desired determinantal identity. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
namespace KM.GibbsWindowExhaustion
open FiniteAlternatingEnsemble FiniteGibbsCorrelations

def enlargeRow {B C m : ℕ} (h : B ≤ C) (x : FiniteRow m B) : FiniteRow m C :=
  ⟨fun i => Fin.castLE h (x.val i), x.property⟩

@[simp] theorem realChamber_enlargeRow (R : Rates) (hL : R.lattice = .halfLine)
    {B C m : ℕ} (h : B ≤ C) (x : FiniteRow m B) :
    realChamber R hL (enlargeRow h x) = realChamber R hL x := rfl

def enlargeOriginal {B C : ℕ} (h : B ≤ C) : (n : ℕ) →
    FiniteOriginalTower B n → FiniteOriginalTower C n
  | 0, p => enlargeRow h p
  | n + 1, p => ((enlargeOriginal h n p.1.1, enlargeRow h p.1.2), enlargeRow h p.2)

@[simp] theorem sourceOriginal_enlarge (R : Rates) (hL : R.lattice = .halfLine)
    {B C : ℕ} (h : B ≤ C) (n : ℕ) (p : FiniteOriginalTower B n) :
    sourceOriginalTower R hL C n (enlargeOriginal h n p) = sourceOriginalTower R hL B n p := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [enlargeOriginal, sourceOriginalTower, realChamber_enlargeRow, ih]

theorem exists_realChamber_preimage (R : Rates) (hL : R.lattice = .halfLine)
    {m : ℕ} (x : Chamber R.lattice m) :
    ∃ (B : ℕ) (y : FiniteRow m B), realChamber R hL y = x := by
  let z := HalfLineChambers.toNatOrdered R hL x
  let B := Finset.univ.sup z.val + 1
  let y : FiniteRow m B := ⟨fun i => ⟨z.val i, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))⟩,
    z.property⟩
  refine ⟨B, y, ?_⟩
  exact HalfLineChambers.sourceOrdered_toNatOrdered R hL x

theorem exists_sourceOriginal_preimage (R : Rates) (hL : R.lattice = .halfLine)
    (n : ℕ) (p : GibbsTower.OriginalTower R n) :
    ∃ (B : ℕ) (q : FiniteOriginalTower B n), sourceOriginalTower R hL B n q = p := by
  induction n with
  | zero => exact exists_realChamber_preimage R hL p
  | succ n ih =>
    obtain ⟨B, q, hq⟩ := ih p.1.1
    obtain ⟨C, y, hy⟩ := exists_realChamber_preimage R hL p.1.2
    obtain ⟨D, z, hz⟩ := exists_realChamber_preimage R hL p.2
    let M := max (max B C) D
    have hB : B ≤ M := le_trans (le_max_left B C) (le_max_left (max B C) D)
    have hC : C ≤ M := le_trans (le_max_right B C) (le_max_left (max B C) D)
    have hD : D ≤ M := le_max_right _ _
    refine ⟨M, ((enlargeOriginal hB n q, enlargeRow hC y), enlargeRow hD z), ?_⟩
    simp only [sourceOriginalTower, sourceOriginal_enlarge, realChamber_enlargeRow, hq, hy, hz, Prod.eta]

def enlargeDual {B C : ℕ} (h : B ≤ C) (n : ℕ) (p : FiniteDualTower B n) :
    FiniteDualTower C n := (enlargeOriginal h n p.1, enlargeRow h p.2)

@[simp] theorem sourceDual_enlarge (R : Rates) (hL : R.lattice = .halfLine)
    {B C : ℕ} (h : B ≤ C) (n : ℕ) (p : FiniteDualTower B n) :
    sourceDualTower R hL C n (enlargeDual h n p) = sourceDualTower R hL B n p := by
  simp only [sourceDualTower, enlargeDual, sourceOriginal_enlarge, realChamber_enlargeRow]

theorem exists_sourceDual_preimage (R : Rates) (hL : R.lattice = .halfLine)
    (n : ℕ) (p : GibbsTower.DualTower R n) :
    ∃ (B : ℕ) (q : FiniteDualTower B n), sourceDualTower R hL B n q = p := by
  obtain ⟨B, q, hq⟩ := exists_sourceOriginal_preimage R hL n p.1
  obtain ⟨C, y, hy⟩ := exists_realChamber_preimage R hL p.2
  refine ⟨max B C, (enlargeOriginal (le_max_left B C) n q, enlargeRow (le_max_right B C) y), ?_⟩
  simp only [sourceDualTower, sourceOriginal_enlarge, realChamber_enlargeRow, hq, hy, Prod.eta]

theorem originalWindow_mono (E : BoundedPaths.Environment) (n : ℕ) :
    Monotone (fun B => (originalWindow E B n : Set (State (2 * n + 1)))) := by
  intro B C h a ha
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
  apply Finset.mem_image.mpr
  refine ⟨enlargeOriginal h n p, Finset.mem_univ _, ?_⟩
  simp only [originalStateMap, sourceOriginal_enlarge]

theorem dualWindow_mono (E : BoundedPaths.Environment) (n : ℕ) :
    Monotone (fun B => (dualWindow E B n : Set (State (2 * n + 2)))) := by
  intro B C h a ha
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
  apply Finset.mem_image.mpr
  refine ⟨enlargeDual h n p, Finset.mem_univ _, ?_⟩
  simp only [dualStateMap, sourceDual_enlarge]

theorem admissible_mem_iUnion_originalWindow (E : BoundedPaths.Environment) (n : ℕ)
    (a : State (2 * n + 1)) (ha : Admissible a) :
    a ∈ ⋃ B, (originalWindow E B n : Set (State (2 * n + 1))) := by
  obtain ⟨B, q, hq⟩ := exists_sourceOriginal_preimage E.rates E.halfLine n
    (GibbsState.originalOfAdmissible E.rates E.halfLine n a ha)
  apply Set.mem_iUnion.mpr
  refine ⟨B, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, ?_⟩⟩
  simp only [originalStateMap, hq, GibbsState.originalState_originalOfAdmissible]

theorem admissible_mem_iUnion_dualWindow (E : BoundedPaths.Environment) (n : ℕ)
    (a : State (2 * n + 2)) (ha : Admissible a) :
    a ∈ ⋃ B, (dualWindow E B n : Set (State (2 * n + 2))) := by
  obtain ⟨B, q, hq⟩ := exists_sourceDual_preimage E.rates E.halfLine n
    (GibbsState.dualOfAdmissible E.rates E.halfLine n a ha)
  apply Set.mem_iUnion.mpr
  refine ⟨B, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, ?_⟩⟩
  simp only [dualStateMap, hq, GibbsState.dualState_dualOfAdmissible]

theorem ae_mem_originalWindow_union (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ a ∂CanonicalGibbsLaw.originalMeasure E n t ht,
      a ∈ ⋃ B, (originalWindow E B n : Set (State (2 * n + 1))) := by
  have ha : ∀ᵐ a ∂CanonicalGibbsLaw.originalMeasure E n t ht, Admissible a :=
    (mem_ae_iff_prob_eq_one (Set.to_countable _).measurableSet).2
      (CanonicalGibbsLaw.originalMeasure_admissible E n t ht)
  exact ha.mono fun a => admissible_mem_iUnion_originalWindow E n a

theorem ae_mem_dualWindow_union (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ a ∂CanonicalGibbsLaw.dualMeasure E n t ht,
      a ∈ ⋃ B, (dualWindow E B n : Set (State (2 * n + 2))) := by
  have ha : ∀ᵐ a ∂CanonicalGibbsLaw.dualMeasure E n t ht, Admissible a :=
    (mem_ae_iff_prob_eq_one (Set.to_countable _).measurableSet).2
      (CanonicalGibbsLaw.dualMeasure_admissible E n t ht)
  exact ha.mono fun a => admissible_mem_iUnion_dualWindow E n a

private theorem exhausting_event_tendsto {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (W : ℕ → Set α) (hm : Monotone W)
    (hW : ∀ᵐ a ∂μ, a ∈ ⋃ B, W B) (A : Set α) :
    Tendsto (fun B => μ.real (W B ∩ A)) atTop (𝓝 (μ.real A)) := by
  have hmono : Monotone (fun B => W B ∩ A) := fun B C h => Set.inter_subset_inter_left A (hm h)
  have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [← Set.iUnion_inter, μ.measure_inter_eq_of_ae hW] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top μ A)).comp h

theorem originalWindowMass_tendsto_one (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (originalWindowMass E n t ht) atTop (𝓝 1) := by
  have h := exhausting_event_tendsto (CanonicalGibbsLaw.originalMeasure E n t ht)
    (fun B => (originalWindow E B n : Set (State (2 * n + 1)))) (originalWindow_mono E n)
    (ae_mem_originalWindow_union E n t ht) Set.univ
  simp only [Set.inter_univ] at h
  have he : (fun B => (CanonicalGibbsLaw.originalMeasure E n t ht).real
      (originalWindow E B n)) = originalWindowMass E n t ht := by
    funext B
    exact (originalWindowMass_eq_probability E n t ht B).symm
  rw [he] at h
  simpa only [Measure.real, measure_univ, ENNReal.toReal_one] using h

theorem dualWindowMass_tendsto_one (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (dualWindowMass E n t ht) atTop (𝓝 1) := by
  have h := exhausting_event_tendsto (CanonicalGibbsLaw.dualMeasure E n t ht)
    (fun B => (dualWindow E B n : Set (State (2 * n + 2)))) (dualWindow_mono E n)
    (ae_mem_dualWindow_union E n t ht) Set.univ
  simp only [Set.inter_univ] at h
  have he : (fun B => (CanonicalGibbsLaw.dualMeasure E n t ht).real
      (dualWindow E B n)) = dualWindowMass E n t ht := by
    funext B
    exact (dualWindowMass_eq_probability E n t ht B).symm
  rw [he] at h
  simpa only [Measure.real, measure_univ, ENNReal.toReal_one] using h

theorem eventually_originalWindowMass_pos (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) : ∀ᶠ B in atTop, 0 < originalWindowMass E n t ht B :=
  (originalWindowMass_tendsto_one E n t ht).eventually (eventually_gt_nhds zero_lt_one)

theorem eventually_dualWindowMass_pos (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) : ∀ᶠ B in atTop, 0 < dualWindowMass E n t ht B :=
  (dualWindowMass_tendsto_one E n t ht).eventually (eventually_gt_nhds zero_lt_one)

theorem eventually_originalGram_ne_zero (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (Q : ℕ) (hQ : 2 * n + 1 ≤ Q) :
    ∀ᶠ B in atTop, (originalGram E t B Q n).det ≠ 0 := by
  filter_upwards [eventually_originalWindowMass_pos E n t ht] with B hB
  exact originalGram_ne_zero E n t ht B Q hQ hB

theorem eventually_dualGram_ne_zero (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (Q : ℕ) (hQ : 2 * n + 2 ≤ Q) :
    ∀ᶠ B in atTop, (dualGram E t B Q n).det ≠ 0 := by
  filter_upwards [eventually_dualWindowMass_pos E n t ht] with B hB
  exact dualGram_ne_zero E n t ht B Q hQ hB

def originalConditionedMass (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (A : Set (State (2 * n + 1))) (B : ℕ) : ℝ :=
  (CanonicalGibbsLaw.originalMeasure E n t ht).real
    ((originalWindow E B n : Set (State (2 * n + 1))) ∩ A) / originalWindowMass E n t ht B

def dualConditionedMass (E : BoundedPaths.Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (A : Set (State (2 * n + 2))) (B : ℕ) : ℝ :=
  (CanonicalGibbsLaw.dualMeasure E n t ht).real
    ((dualWindow E B n : Set (State (2 * n + 2))) ∩ A) / dualWindowMass E n t ht B

theorem originalConditionedMass_tendsto (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (A : Set (State (2 * n + 1))) :
    Tendsto (originalConditionedMass E n t ht A) atTop
      (𝓝 ((CanonicalGibbsLaw.originalMeasure E n t ht).real A)) := by
  have h := (exhausting_event_tendsto (CanonicalGibbsLaw.originalMeasure E n t ht)
    (fun B => (originalWindow E B n : Set (State (2 * n + 1)))) (originalWindow_mono E n)
    (ae_mem_originalWindow_union E n t ht) A).div
      (originalWindowMass_tendsto_one E n t ht) one_ne_zero
  have he : ((fun B => (CanonicalGibbsLaw.originalMeasure E n t ht).real
      ((originalWindow E B n : Set (State (2 * n + 1))) ∩ A)) /
      originalWindowMass E n t ht) = originalConditionedMass E n t ht A := by funext B; rfl
  rw [he, div_one] at h
  exact h

theorem dualConditionedMass_tendsto (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (A : Set (State (2 * n + 2))) :
    Tendsto (dualConditionedMass E n t ht A) atTop
      (𝓝 ((CanonicalGibbsLaw.dualMeasure E n t ht).real A)) := by
  have h := (exhausting_event_tendsto (CanonicalGibbsLaw.dualMeasure E n t ht)
    (fun B => (dualWindow E B n : Set (State (2 * n + 2)))) (dualWindow_mono E n)
    (ae_mem_dualWindow_union E n t ht) A).div
      (dualWindowMass_tendsto_one E n t ht) one_ne_zero
  have he : ((fun B => (CanonicalGibbsLaw.dualMeasure E n t ht).real
      ((dualWindow E B n : Set (State (2 * n + 2))) ∩ A)) /
      dualWindowMass E n t ht) = dualConditionedMass E n t ht A := by funext B; rfl
  rw [he, div_one] at h
  exact h

end KM.GibbsWindowExhaustion
