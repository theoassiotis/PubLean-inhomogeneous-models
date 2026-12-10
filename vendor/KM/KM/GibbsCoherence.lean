module

public import KM.CanonicalGibbsLaw
public import KM.GibbsPacked

/-! Actual coherence of the constructed finite Gibbs laws. The top-row
coherence is supplied by the checked normalized Doob intertwinings and the
packed singleton links. This module does not identify the Gibbs laws with
the alternating push-block evolution or construct an infinite law. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators ENNReal
namespace KM.GibbsCoherence
open GibbsTower GibbsState

/-- Coherence of the actual dual spectral top with the same-size link. -/
theorem top_bind_same (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    (CanonicalGibbsLaw.top E true n t ht).bind (NormalizedLinks.samePMF E.positive E.halfLine) =
      CanonicalGibbsLaw.top E false n t ht := by
  apply PMF.ext
  intro y
  simp only [PMF.bind_apply, CanonicalGibbsLaw.top_apply, NormalizedLinks.samePMF_apply,
    PackedSpectralLaw.kernel, ite_true]
  change compose (fun x z => ENNReal.ofReal (DoobTransform.dual E.rates E.halfLine n t x z))
    (fun x z => ENNReal.ofReal (NormalizedLinks.same E.rates E.halfLine x z))
      (GibbsPacked.packedRow E.rates E.halfLine (n + 1)) y = _
  rw [DoobTransform.intertwiningSame E n t ht]
  change (∑' z, NormalizedLinks.samePMF E.positive E.halfLine
    (GibbsPacked.packedRow E.rates E.halfLine (n + 1)) z *
      ENNReal.ofReal (DoobTransform.original E.rates E.halfLine n t z y)) = _
  rw [GibbsPacked.samePMF_packed]
  simp [PMF.pure_apply, ite_mul]
  rfl

/-- Coherence of the actual next original spectral top with the Up link. -/
theorem top_bind_up (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    (CanonicalGibbsLaw.top E false (n + 1) t ht).bind (NormalizedLinks.upPMF E.positive E.halfLine) =
      CanonicalGibbsLaw.top E true n t ht := by
  apply PMF.ext
  intro y
  simp only [PMF.bind_apply, CanonicalGibbsLaw.top_apply, NormalizedLinks.upPMF_apply,
    PackedSpectralLaw.kernel, ite_true]
  change compose (fun x z => ENNReal.ofReal (DoobTransform.original E.rates E.halfLine (n + 1) t x z))
    (fun x z => ENNReal.ofReal (NormalizedLinks.up E.rates E.halfLine x z))
      (GibbsPacked.packedRow E.rates E.halfLine (n + 2)) y = _
  rw [DoobTransform.intertwiningUp E (n + 1) t ht]
  change (∑' z, NormalizedLinks.upPMF E.positive E.halfLine
    (GibbsPacked.packedRow E.rates E.halfLine (n + 2)) z *
      ENNReal.ofReal (DoobTransform.dual E.rates E.halfLine n t z y)) = _
  rw [GibbsPacked.upPMF_packed]
  simp [PMF.pure_apply, ite_mul]
  rfl

/-- Generic removal of the top dual row, for any prescribed top PMF. -/
theorem dualLaw_map_prefix {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (top : PMF (Chamber R.lattice (n + 1))) :
    (dualLaw hR hL n top).map Prod.fst =
      originalLaw hR hL n (top.bind (NormalizedLinks.samePMF hR hL)) := by
  simp only [dualLaw, dualGiven, originalLaw, PMF.map_bind, PMF.map_comp,
    Function.comp_def, PMF.bind_bind]
  simp only [← Function.id_def, PMF.map_id]

/-- Generic removal of the top original row. -/
theorem originalLaw_map_prefix {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (top : PMF (Chamber R.lattice (n + 2))) :
    (originalLaw hR hL (n + 1) top).map Prod.fst =
      dualLaw hR hL n (top.bind (NormalizedLinks.upPMF hR hL)) := by
  simp only [originalLaw, originalGiven_succ, dualLaw, PMF.map_bind, PMF.map_comp,
    Function.comp_def, PMF.bind_bind]
  simp only [← Function.id_def, PMF.map_id]

theorem dualStateLaw_map_dropTop {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (top : PMF (Chamber R.lattice (n + 1))) :
    (dualStateLaw hR hL n top).map dropTop =
      originalStateLaw hR hL n (top.bind (NormalizedLinks.samePMF hR hL)) := by
  calc
    _ = ((dualLaw hR hL n top).map Prod.fst).map (originalState R hL n) := by
      simp only [dualStateLaw, PMF.map_comp]
      congr 1
      funext p
      exact dropTop_dualState R hL n p
    _ = _ := by rw [dualLaw_map_prefix]; rfl

theorem originalStateLaw_map_dropTop {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (top : PMF (Chamber R.lattice (n + 2))) :
    (originalStateLaw hR hL (n + 1) top).map dropTop =
      dualStateLaw hR hL n (top.bind (NormalizedLinks.upPMF hR hL)) := by
  calc
    _ = ((originalLaw hR hL (n + 1) top).map Prod.fst).map (dualState R hL n) := by
      simp only [originalStateLaw, PMF.map_comp]
      congr 1
      funext p
      exact dropTop_originalState_succ R hL n p
    _ = _ := by rw [originalLaw_map_prefix]; rfl

/-- Adjacent-depth coherence of the actual canonical Gibbs laws. -/
theorem canonical_dual_map_dropTop (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    (CanonicalGibbsLaw.dual E n t ht).map dropTop = CanonicalGibbsLaw.original E n t ht := by
  rw [CanonicalGibbsLaw.dual, CanonicalGibbsLaw.original, dualStateLaw_map_dropTop,
    top_bind_same]

theorem canonical_original_map_dropTop (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    (CanonicalGibbsLaw.original E (n + 1) t ht).map dropTop = CanonicalGibbsLaw.dual E n t ht := by
  rw [CanonicalGibbsLaw.original, CanonicalGibbsLaw.dual, originalStateLaw_map_dropTop,
    top_bind_up]

theorem canonical_original_zero (E : BoundedPaths.Environment) (n : ℕ) :
    CanonicalGibbsLaw.original E n 0 le_rfl = PMF.pure (packed (2 * n + 1)) := by
  rw [CanonicalGibbsLaw.original, CanonicalGibbsLaw.top_zero]
  exact GibbsPacked.originalStateLaw_packed E.positive E.halfLine n

theorem canonical_dual_zero (E : BoundedPaths.Environment) (n : ℕ) :
    CanonicalGibbsLaw.dual E n 0 le_rfl = PMF.pure (packed (2 * n + 2)) := by
  rw [CanonicalGibbsLaw.dual, CanonicalGibbsLaw.top_zero]
  exact GibbsPacked.dualStateLaw_packed E.positive E.halfLine n

/-- Literal finite square restriction, for a smaller or equal depth. -/
def restrictState {m n : ℕ} (h : m ≤ n) (a : State n) : State m :=
  fun l i => a (Fin.castLE h l) (Fin.castLE h i)

theorem restrictState_eq_entry {m n : ℕ} (h : m ≤ n) (a : State n) :
    restrictState h a = fun l i => entry a l.val i.val := by
  funext l i
  simp [restrictState, entry, lt_of_lt_of_le l.isLt h, lt_of_lt_of_le i.isLt h]
  rfl

@[simp] theorem restrictState_self (n : ℕ) : restrictState (le_refl n) = (id : State n → State n) := rfl

theorem restrictState_comp {m n d : ℕ} (hmn : m ≤ n) (hnd : n ≤ d) (a : State d) :
    restrictState hmn (restrictState hnd a) = restrictState (hmn.trans hnd) a := rfl

/-- All odd-depth restrictions of the actual canonical laws. -/
theorem original_restrict_original (E : BoundedPaths.Environment) {m n : ℕ} (hmn : m ≤ n)
    (t : ℝ) (ht : 0 ≤ t) :
    (CanonicalGibbsLaw.original E n t ht).map
      (restrictState (show 2 * m + 1 ≤ 2 * n + 1 by omega)) =
      CanonicalGibbsLaw.original E m t ht := by
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    change (CanonicalGibbsLaw.original E 0 t ht).map id = _
    exact PMF.map_id _
  | succ n ih =>
    by_cases hm : m = n + 1
    · subst m
      change (CanonicalGibbsLaw.original E (n + 1) t ht).map id = _
      exact PMF.map_id _
    · have hmn' : m ≤ n := by omega
      calc
        _ = (((CanonicalGibbsLaw.original E (n + 1) t ht).map (@dropTop (2 * n + 2))).map
            (@dropTop (2 * n + 1))).map
            (restrictState (show 2 * m + 1 ≤ 2 * n + 1 by omega)) := by
          simp only [PMF.map_comp]
          congr 1
        _ = (CanonicalGibbsLaw.original E n t ht).map
            (restrictState (show 2 * m + 1 ≤ 2 * n + 1 by omega)) := by
          rw [canonical_original_map_dropTop, canonical_dual_map_dropTop]
        _ = _ := ih hmn'

/-- All positive even-depth restrictions of the actual canonical laws. -/
theorem dual_restrict_dual (E : BoundedPaths.Environment) {m n : ℕ} (hmn : m ≤ n)
    (t : ℝ) (ht : 0 ≤ t) :
    (CanonicalGibbsLaw.dual E n t ht).map
      (restrictState (show 2 * m + 2 ≤ 2 * n + 2 by omega)) =
      CanonicalGibbsLaw.dual E m t ht := by
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    change (CanonicalGibbsLaw.dual E 0 t ht).map id = _
    exact PMF.map_id _
  | succ n ih =>
    by_cases hm : m = n + 1
    · subst m
      change (CanonicalGibbsLaw.dual E (n + 1) t ht).map id = _
      exact PMF.map_id _
    · have hmn' : m ≤ n := by omega
      calc
        _ = (((CanonicalGibbsLaw.dual E (n + 1) t ht).map (@dropTop (2 * n + 3))).map
            (@dropTop (2 * n + 2))).map
            (restrictState (show 2 * m + 2 ≤ 2 * n + 2 by omega)) := by
          simp only [PMF.map_comp]
          congr 1
        _ = (CanonicalGibbsLaw.dual E n t ht).map
            (restrictState (show 2 * m + 2 ≤ 2 * n + 2 by omega)) := by
          rw [canonical_dual_map_dropTop E (n + 1) t ht, canonical_original_map_dropTop E n t ht]
        _ = _ := ih hmn'

/-- Odd-depth marginals of every larger even-depth law. -/
theorem dual_restrict_original (E : BoundedPaths.Environment) {m n : ℕ} (hmn : m ≤ n)
    (t : ℝ) (ht : 0 ≤ t) :
    (CanonicalGibbsLaw.dual E n t ht).map
      (restrictState (show 2 * m + 1 ≤ 2 * n + 2 by omega)) =
      CanonicalGibbsLaw.original E m t ht := by
  calc
    _ = ((CanonicalGibbsLaw.dual E n t ht).map (@dropTop (2 * n + 1))).map
        (restrictState (show 2 * m + 1 ≤ 2 * n + 1 by omega)) := by
      simp only [PMF.map_comp]
      congr 1
    _ = _ := by rw [canonical_dual_map_dropTop, original_restrict_original E hmn]

/-- Even-depth marginals of every larger odd-depth law. -/
theorem original_restrict_dual (E : BoundedPaths.Environment) {m n : ℕ} (hmn : m < n)
    (t : ℝ) (ht : 0 ≤ t) :
    (CanonicalGibbsLaw.original E n t ht).map
      (restrictState (show 2 * m + 2 ≤ 2 * n + 1 by omega)) =
      CanonicalGibbsLaw.dual E m t ht := by
  cases n with
  | zero => omega
  | succ n =>
    calc
      _ = ((CanonicalGibbsLaw.original E (n + 1) t ht).map (@dropTop (2 * n + 2))).map
          (restrictState (show 2 * m + 2 ≤ 2 * n + 2 by omega)) := by
        simp only [PMF.map_comp]
        congr 1
      _ = _ := by
        rw [canonical_original_map_dropTop, dual_restrict_dual E (show m ≤ n by omega)]

theorem canonical_originalMeasure_zero (E : BoundedPaths.Environment) (n : ℕ) :
    CanonicalGibbsLaw.originalMeasure E n 0 le_rfl =
      MeasureTheory.Measure.dirac (packed (2 * n + 1)) := by
  rw [CanonicalGibbsLaw.originalMeasure, canonical_original_zero, PMF.toMeasure_pure]

theorem canonical_dualMeasure_zero (E : BoundedPaths.Environment) (n : ℕ) :
    CanonicalGibbsLaw.dualMeasure E n 0 le_rfl =
      MeasureTheory.Measure.dirac (packed (2 * n + 2)) := by
  rw [CanonicalGibbsLaw.dualMeasure, canonical_dual_zero, PMF.toMeasure_pure]

#print axioms top_bind_same
#print axioms top_bind_up
#print axioms canonical_dual_map_dropTop
#print axioms canonical_original_map_dropTop
#print axioms canonical_original_zero
#print axioms canonical_dual_zero
#print axioms original_restrict_original
#print axioms dual_restrict_dual
#print axioms dual_restrict_original
#print axioms original_restrict_dual

end KM.GibbsCoherence
