module

public import KM.GibbsState

/-! Packed-top Gibbs laws are the literal packed configurations at every
finite depth. The singleton-support proof uses the half-line wall and both
actual normalized links, without any assertion about time evolution. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators ENNReal
namespace KM.GibbsPacked
open GibbsTower GibbsState

def packedRow (R : Rates) (hL : R.lattice = .halfLine) (m : ℕ) : Chamber R.lattice m :=
  HalfLineChambers.sourceOrdered R hL ⟨Fin.val, fun _ _ h => h⟩

@[simp] theorem packedRow_val (R : Rates) (hL : R.lattice = .halfLine)
    (m : ℕ) (i : Fin m) : ((packedRow R hL m).val i).val = (i.val : ℤ) := rfl

theorem up_packed_unique (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (y : Chamber R.lattice n) (h : InterlacesUp y (packedRow R hL (n + 1))) :
    y = packedRow R hL n := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  have hi := h i
  change (i.val : ℤ) ≤ (y.val i).val ∧ (y.val i).val < (i.val : ℤ) + 1 at hi
  change (y.val i).val = (i.val : ℤ)
  omega

theorem same_packed_unique (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ)
    (y : Chamber R.lattice (n + 1)) (h : InterlacesSame y (packedRow R hL (n + 1))) :
    y = packedRow R hL (n + 1) := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  have hu : (y.val i).val ≤ (i.val : ℤ) := h.1 i
  change (y.val i).val = (i.val : ℤ)
  by_cases hi : i = 0
  · subst i
    have hl := HalfLineChambers.site_nonneg R hL (y.val 0)
    simp only [Fin.val_zero, Int.natCast_zero] at hu ⊢
    omega
  · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi
    have hl := h.2 j.castSucc j.succ (by simp)
    change (j.val : ℤ) < (y.val j.succ).val at hl
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at hu ⊢
    omega

/-- A PMF concentrated on one specified point is exactly its pure law. -/
theorem eq_pure_of_support_subset {α : Type*} (p : PMF α) (x : α)
    (h : ∀ y ∈ p.support, y = x) : p = PMF.pure x := by
  have hz (y : α) (hy : y ≠ x) : p y = 0 := by
    apply (p.apply_eq_zero_iff y).mpr
    intro hp
    exact hy (h y hp)
  have hx : p x = 1 := by
    have hm := p.tsum_coe
    rw [tsum_eq_single x (fun y hy => hz y hy)] at hm
    exact hm
  apply PMF.ext
  intro y
  by_cases hy : y = x
  · subst y
    simp [hx]
  · simp [hy, hz y hy]

theorem upPMF_packed {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) :
    NormalizedLinks.upPMF hR hL (packedRow R hL (n + 1)) = PMF.pure (packedRow R hL n) := by
  apply eq_pure_of_support_subset
  intro y hy
  apply up_packed_unique R hL n y
  exact (up_mass_ne_zero_iff hR hL _ _).mp hy

theorem samePMF_packed {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) :
    NormalizedLinks.samePMF hR hL (packedRow R hL (n + 1)) =
      PMF.pure (packedRow R hL (n + 1)) := by
  apply eq_pure_of_support_subset
  intro y hy
  apply same_packed_unique R hL n y
  exact (same_mass_ne_zero_iff hR hL _ _).mp hy

def packedOriginalTower (R : Rates) (hL : R.lattice = .halfLine) :
    (n : ℕ) → OriginalTower R n
  | 0 => packedRow R hL 1
  | n + 1 => ((packedOriginalTower R hL n, packedRow R hL (n + 1)), packedRow R hL (n + 2))

def packedDualTower (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ) : DualTower R n :=
  (packedOriginalTower R hL n, packedRow R hL (n + 1))

@[simp] theorem originalTop_packedOriginalTower (R : Rates) (hL : R.lattice = .halfLine)
    (n : ℕ) : originalTop R n (packedOriginalTower R hL n) = packedRow R hL (n + 1) := by
  cases n <;> rfl

@[simp] theorem dualTop_packedDualTower (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ) :
    dualTop R n (packedDualTower R hL n) = packedRow R hL (n + 1) := rfl

/-- Every conditional packed original Gibbs tower is deterministic. -/
theorem originalGiven_packed {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) :
    originalGiven hR hL n (packedRow R hL (n + 1)) = PMF.pure (packedOriginalTower R hL n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hd : dualGiven hR hL n (packedRow R hL (n + 1)) =
        PMF.pure (packedDualTower R hL n) := by
      rw [dualGiven, samePMF_packed, PMF.pure_bind, ih, PMF.pure_map]
      rfl
    rw [originalGiven_succ, upPMF_packed, PMF.pure_bind, hd, PMF.pure_map]
    rfl

theorem dualGiven_packed {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) :
    dualGiven hR hL n (packedRow R hL (n + 1)) = PMF.pure (packedDualTower R hL n) := by
  rw [dualGiven, samePMF_packed, PMF.pure_bind, originalGiven_packed, PMF.pure_map]
  rfl

theorem chamberRow_packedRow (R : Rates) (hL : R.lattice = .halfLine)
    {d m : ℕ} (hm : rowSize d = m) : chamberRow hm (packedRow R hL m) = Fin.val := by
  funext i
  simp [chamberRow, packedRow, HalfLineChambers.sourceOrdered, HalfLineChambers.natSite]

theorem stack_packed (d : ℕ) : stack (packed d) Fin.val = packed (d + 1) := by
  funext l i
  by_cases hl : l.val < d
  · by_cases hi : i.val < d
    · simp [stack, packed, hl, hi]
    · have hn : ¬ i.val < rowSize l.val := by have := rowSize_le l.val; omega
      simp [stack, packed, hl, hi, hn]
  · have he : l.val = d := by have := l.isLt; omega
    simp [stack, packed, paddedRow, he]

                                                                             
theorem originalState_packedTower (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ) :
    originalState R hL n (packedOriginalTower R hL n) = packed (2 * n + 1) := by
  induction n with
  | zero =>
    change stack (fun i : Fin 0 => Fin.elim0 i) (chamberRow (rowSize_even 0) (packedRow R hL 1)) = _
    rw [chamberRow_packedRow]
    have he : (fun i : Fin 0 => Fin.elim0 i) = packed 0 := Subsingleton.elim _ _
    rw [he, stack_packed]
  | succ n ih =>
    simp only [packedOriginalTower, originalState, chamberRow_packedRow, ih]
    exact (congrArg (fun a : State (2 * n + 2) => stack a Fin.val)
      (stack_packed (2 * n + 1))).trans (stack_packed (2 * n + 2))

theorem dualState_packedTower (R : Rates) (hL : R.lattice = .halfLine) (n : ℕ) :
    dualState R hL n (packedDualTower R hL n) = packed (2 * n + 2) := by
  simp only [dualState, packedDualTower, originalState_packedTower, chamberRow_packedRow,
    stack_packed]

/-- Exact all-depth packed initialization of the actual square-state Gibbs PMF. -/
theorem originalStateLaw_packed {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) :
    originalStateLaw hR hL n (PMF.pure (packedRow R hL (n + 1))) =
      PMF.pure (packed (2 * n + 1)) := by
  rw [originalStateLaw, originalLaw, PMF.pure_bind, originalGiven_packed,
    PMF.pure_map, originalState_packedTower]

theorem dualStateLaw_packed {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) :
    dualStateLaw hR hL n (PMF.pure (packedRow R hL (n + 1))) =
      PMF.pure (packed (2 * n + 2)) := by
  rw [dualStateLaw, dualLaw, PMF.pure_bind, dualGiven_packed,
    PMF.pure_map, dualState_packedTower]

theorem originalStateMeasure_packed {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) :
    originalStateMeasure hR hL n (PMF.pure (packedRow R hL (n + 1))) =
      MeasureTheory.Measure.dirac (packed (2 * n + 1)) := by
  rw [originalStateMeasure, originalStateLaw_packed, PMF.toMeasure_pure]

theorem dualStateMeasure_packed {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) :
    dualStateMeasure hR hL n (PMF.pure (packedRow R hL (n + 1))) =
      MeasureTheory.Measure.dirac (packed (2 * n + 2)) := by
  rw [dualStateMeasure, dualStateLaw_packed, PMF.toMeasure_pure]

#print axioms upPMF_packed
#print axioms samePMF_packed
#print axioms originalGiven_packed
#print axioms dualGiven_packed
#print axioms originalStateLaw_packed
#print axioms dualStateLaw_packed
#print axioms originalStateMeasure_packed
#print axioms dualStateMeasure_packed

end KM.GibbsPacked
