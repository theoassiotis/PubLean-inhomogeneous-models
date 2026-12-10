module

public import KM.Graphical.BlockFlowDifferencesAlgebra
public import KM.Graphical.BlockFlowDifferencesRows

/-! The undressed two-level graphical kernels are determinants of double
finite differences. Every term of each difference uses the actual common
clock CDF, with the exact shifted rows permitted by weak interlacing. -/
@[expose] public section
noncomputable section
open scoped ENNReal NNReal BigOperators
open MeasureTheory Filter Set

namespace KM.Graphical.BlockFlowDifferencesEvents

open InfiniteFlow BlockKernels BlockFlowProbability
open BlockFlowDifferencesAlgebra BlockFlowDifferencesRows

def rowSwitch {p q : ℕ} : Fin p ⊕ Fin q → Bool := Sum.elim (fun _ => false) (fun _ => true)

def colSwitch {p q : ℕ} : Fin p ⊕ Fin q → Bool := Sum.elim (fun _ => true) (fun _ => false)

/-- The start shifts in the lower and upper formulae are +1 and −1. -/
def selectedStart (dual : Bool) {p q : ℕ} (x : Fin p → ℤ) (y : Fin q → ℤ)
    (i : Fin p ⊕ Fin q) (b : Bool) : ℤ :=
  Sum.elim x (fun j => if dual then y j - inc b else y j + inc b) i

/-- The cutoff shifts in the lower and upper formulae are −1 and +1. -/
def selectedCutoff (dual : Bool) {p q : ℕ} (x' : Fin p → ℤ) (y' : Fin q → ℤ)
    (i : Fin p ⊕ Fin q) (d : Bool) : ℤ :=
  Sum.elim (fun j => if dual then x' j + inc d else x' j - inc d) y' i

def test (R : Rates) (dual : Bool) {p q : ℕ} (t : ℝ)
    (x x' : Fin p → ℤ) (y y' : Fin q → ℤ)
    (i : Fin p ⊕ Fin q) (b d : Bool) (ω : Sample) : Prop :=
  let z := flow (activeRates R dual) 0 t (selectedStart dual x y i b) ω
  if dual then selectedCutoff dual x' y' i d ≤ z else z ≤ selectedCutoff dual x' y' i d

/-- The pointwise atom and adjacent cut tests for the joint event. -/
def localEvent (R : Rates) (dual : Bool) {p q : ℕ} (t : ℝ)
    (x x' : Fin p → ℤ) (y y' : Fin q → ℤ)
    (i : Fin p ⊕ Fin q) (ω : Sample) : Prop :=
  match i with
  | .inl i => flow (activeRates R dual) 0 t (x i) ω = x' i
  | .inr j =>
    if dual then
      y' j ≤ flow (activeRates R dual) 0 t (y j) ω ∧
        flow (activeRates R dual) 0 t (y j - 1) ω < y' j
    else
      flow (activeRates R dual) 0 t (y j) ω ≤ y' j ∧
        y' j < flow (activeRates R dual) 0 t (y j + 1) ω

def entry (R : Rates) (dual : Bool) {p q : ℕ} (t : ℝ)
    (rank : (Fin p ⊕ Fin q) ≃ Fin (p+q))
    (x x' : Fin p → ℤ) (y y' : Fin q → ℤ) (i j : Fin p ⊕ Fin q) (b d : Bool) : ℝ :=
  cumulativeInt R dual dual t (selectedStart dual x y i b) (selectedCutoff dual x' y' j d) -
    truth (if dual then rank j < rank i else rank i < rank j)

def differenceMatrix (R : Rates) (dual : Bool) {p q : ℕ} (t : ℝ)
    (rank : (Fin p ⊕ Fin q) ≃ Fin (p+q)) (x x' : Fin p → ℤ) (y y' : Fin q → ℤ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  Matrix.of fun i j => ∑ b : Bool, ∑ d : Bool,
    shiftWeight (rowSwitch i) b * shiftWeight (colSwitch j) d * entry R dual t rank x x' y y' i j b d

theorem truth_lower_atom (z x : ℤ) : truth (z ≤ x) - truth (z ≤ x-1) = truth (z = x) := by
  unfold truth
  split_ifs <;> first | omega | norm_num

theorem truth_upper_atom (z x : ℤ) : truth (x ≤ z) - truth (x+1 ≤ z) = truth (z = x) := by
  unfold truth
  split_ifs <;> first | omega | norm_num

theorem truth_lower_interval (a b y : ℤ) (h : a ≤ b) :
    truth (a ≤ y) - truth (b ≤ y) = truth (a ≤ y ∧ y < b) := by
  unfold truth
  split_ifs <;> first | omega | norm_num

theorem truth_upper_interval (a b y : ℤ) (h : a ≤ b) :
    truth (y ≤ b) - truth (y ≤ a) = truth (y ≤ b ∧ a < y) := by
  unfold truth
  split_ifs <;> first | omega | norm_num

theorem measurable_test (R : Rates) (dual : Bool) {p q : ℕ} (t : ℝ)
    (x x' : Fin p → ℤ) (y y' : Fin q → ℤ) (i : Fin p ⊕ Fin q) (b d : Bool) :
    MeasurableSet {ω | test R dual t x x' y y' i b d ω} := by
  cases dual
  · exact measurableSet_le (flow_measurable _ _ _ _) measurable_const
  · exact measurableSet_le measurable_const (flow_measurable _ _ _ _)

theorem measurable_localEvent (R : Rates) (dual : Bool) {p q : ℕ} (t : ℝ)
    (x x' : Fin p → ℤ) (y y' : Fin q → ℤ) (i : Fin p ⊕ Fin q) :
    MeasurableSet {ω | localEvent R dual t x x' y y' i ω} := by
  cases i with
  | inl i => exact measurableSet_eq_fun (flow_measurable _ _ _ _) measurable_const
  | inr j =>
    cases dual
    · exact (measurableSet_le (flow_measurable _ _ _ _) measurable_const).inter
        (measurableSet_lt measurable_const (flow_measurable _ _ _ _))
    · exact (measurableSet_le measurable_const (flow_measurable _ _ _ _)).inter
        (measurableSet_lt (flow_measurable _ _ _ _) measurable_const)

theorem local_difference (R : Rates) (dual : Bool) {p q : ℕ} (t : ℝ)
    (x x' : Fin p → ℤ) (y y' : Fin q → ℤ) (ω : Sample)
    (hm : Monotone fun z => flow (activeRates R dual) 0 t z ω) (i : Fin p ⊕ Fin q) :
    (∑ b : Bool, ∑ d : Bool, shiftWeight (rowSwitch i) b * shiftWeight (colSwitch i) d *
      truth (test R dual t x x' y y' i b d ω)) =
      truth (localEvent R dual t x x' y y' i ω) := by
  cases i with
  | inl i =>
    cases dual
    · simpa [test, selectedStart, selectedCutoff, inc, Fintype.sum_bool, shiftWeight, rowSwitch,
        colSwitch, localEvent, sub_eq_add_neg, add_comm, activeRates] using
        truth_lower_atom (flow R 0 t (x i) ω) (x' i)
    · simpa [test, selectedStart, selectedCutoff, inc, Fintype.sum_bool, shiftWeight, rowSwitch,
        colSwitch, localEvent, sub_eq_add_neg, add_comm, activeRates] using
        truth_upper_atom (flow (dualRates R) 0 t (x i) ω) (x' i)
  | inr j =>
    cases dual
    · simpa [test, selectedStart, selectedCutoff, inc, Fintype.sum_bool, shiftWeight, rowSwitch,
        colSwitch, localEvent, sub_eq_add_neg, add_comm, activeRates] using
        truth_lower_interval (flow R 0 t (y j) ω) (flow R 0 t (y j+1) ω) (y' j)
          (hm (by omega))
    · simpa [test, selectedStart, selectedCutoff, inc, Fintype.sum_bool, shiftWeight, rowSwitch,
        colSwitch, localEvent, sub_eq_add_neg, add_comm, activeRates] using
        truth_upper_interval (flow (dualRates R) 0 t (y j-1) ω) (flow (dualRates R) 0 t (y j) ω) (y' j)
          (hm (by omega))

/-- Reindex the weak CDF to physical block indices for any fixed pair of
shift profiles. Its determinant is unchanged by the common reindexing. -/
theorem cdf_profile (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {p q : ℕ}
    (rank : (Fin p ⊕ Fin q) ≃ Fin (p+q)) (t : ℝ≥0)
    (x x' : Fin p → ℤ) (y y' : Fin q → ℤ) (f g : Fin p ⊕ Fin q → Bool)
    (hs : Monotone fun k => selectedStart dual x y (rank.symm k) (f (rank.symm k)))
    (hc : Monotone fun k => selectedCutoff dual x' y' (rank.symm k) (g (rank.symm k)))
    (hl : dual = false → ∀ i, InLattice R.lattice (selectedStart dual x y i (f i)))
    (hu : dual = true → ∀ i, InLattice R.lattice (selectedCutoff dual x' y' i (g i))) :
    (law (activeRates R dual)).real {ω | ∀ i, test R dual t x x' y y' i (f i) (g i) ω} =
      (Matrix.of fun i j => entry R dual t rank x x' y y' i j (f i) (g j)).det := by
  let X : Fin (p+q) → ℤ := fun k => selectedStart dual x y (rank.symm k) (f (rank.symm k))
  let Y : Fin (p+q) → ℤ := fun k => selectedCutoff dual x' y' (rank.symm k) (g (rank.symm k))
  have h := CoalescingCDFWeak.distribution_formula_weak R hA dual X Y hs hc
    (fun h k => hl h (rank.symm k)) (fun h k => hu h (rank.symm k)) t
  let M : Matrix (Fin (p+q)) (Fin (p+q)) ℝ :=
    Matrix.of fun i j => cumulativeInt R dual dual t (X i) (Y j) - CoalescingCDFAlgebra.correction dual i j
  have he : {ω | ∀ i, test R dual t x x' y y' i (f i) (g i) ω} =
      {ω | ∀ k, if dual then Y k ≤ CoalescingCDFWeak.rawEndpoints R dual X t ω k
        else CoalescingCDFWeak.rawEndpoints R dual X t ω k ≤ Y k} := by
    ext ω
    constructor
    · intro h k
      exact h (rank.symm k)
    · intro h i
      have hi := h (rank i)
      simpa [X, Y, CoalescingCDFWeak.rawEndpoints, test] using hi
  rw [he, h]
  change M.det = _
  rw [← Matrix.det_submatrix_equiv_self rank M]
  congr 1
  ext i j
  simp [M, X, Y, entry, truth, CoalescingCDFAlgebra.correction]

theorem localEvent_eq_det (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {p q : ℕ}
    (rank : (Fin p ⊕ Fin q) ≃ Fin (p+q)) (t : ℝ≥0)
    (x x' : Fin p → ℤ) (y y' : Fin q → ℤ)
    (hs : ∀ f : Fin p ⊕ Fin q → Bool,
      Monotone fun k => selectedStart dual x y (rank.symm k) (f (rank.symm k)))
    (hc : ∀ g : Fin p ⊕ Fin q → Bool,
      Monotone fun k => selectedCutoff dual x' y' (rank.symm k) (g (rank.symm k)))
    (hl : ∀ f : Fin p ⊕ Fin q → Bool, dual = false →
      ∀ i, InLattice R.lattice (selectedStart dual x y i (f i)))
    (hu : ∀ g : Fin p ⊕ Fin q → Bool, dual = true →
      ∀ i, InLattice R.lattice (selectedCutoff dual x' y' i (g i))) :
    (law (activeRates R dual)).real {ω | ∀ i, localEvent R dual t x x' y y' i ω} =
      (differenceMatrix R dual t rank x x' y y').det := by
  apply real_event_eq_det_double_sum _ (fun i => shiftWeight (rowSwitch i))
    (fun j => shiftWeight (colSwitch j)) (entry R dual t rank x x' y y')
    (test R dual t x x' y y') (localEvent R dual t x x' y y')
    (measurable_test R dual t x x' y y') (measurable_localEvent R dual t x x' y y')
  · filter_upwards [AdmissibleCoalescingLaw.ae_active_nonnegativeGood R hA dual] with ω hω
    exact local_difference R dual t x x' y y' ω
      (NaturalNonnegativeFlow.flow_monotone hω 0 le_rfl t)
  · intro f g
    exact cdf_profile R hA dual rank t x x' y y' f g (hs f) (hc g) (hl f) (hu g)

theorem upEvent_eq_det (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a b : UpState R n) :
    (law R).real (upEvent R 0 t a b) =
      (differenceMatrix R false t (upRank n) (rowInt a.x) (rowInt b.x)
        (rowInt a.y) (rowInt b.y)).det := by
  have he : upEvent R 0 t a b =ᵐ[law R]
      {ω | ∀ i, localEvent R false t (rowInt a.x) (rowInt b.x) (rowInt a.y) (rowInt b.y) i ω} := by
    filter_upwards [NaturalProperFlow.ae_admissible_properGood R hA] with ω hω
    apply propext
    rw [upEvent_iff hω 0 t le_rfl t.property a b]
    constructor
    · intro h i
      cases i with
      | inl i => exact h.1 i
      | inr i => exact h.2 i
    · intro h
      exact ⟨fun i => h (.inl i), fun i => h (.inr i)⟩
  rw [measureReal_def, measure_congr he, ← measureReal_def]
  apply localEvent_eq_det R hA false (upRank n) t
  · intro f
    have hf (i : UpIndex n) : selectedStart false (rowInt a.x) (rowInt a.y) i (f i) = upStart a f i := by
      cases i <;> rfl
    have hm := monotone_upStart a f
    change Monotone (fun k => upStart a f ((upRank n).symm k)) at hm
    simpa only [hf] using hm
  · intro g
    have hg (i : UpIndex n) : selectedCutoff false (rowInt b.x) (rowInt b.y) i (g i) = upCutoff b g i := by
      cases i <;> rfl
    have hm := monotone_upCutoff b g
    change Monotone (fun k => upCutoff b g ((upRank n).symm k)) at hm
    simpa only [hg] using hm
  · intro f _ i
    cases i with
    | inl i => exact (a.x.val i).property
    | inr i => exact upStart_live a f (.inr i)
  · simp

theorem sameEvent_eq_det (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    (t : ℝ≥0) (a b : SameState R n) :
    (law (dualRates R)).real (sameEvent R 0 t a b) =
      (differenceMatrix R true t (sameRank n) (rowInt a.x) (rowInt b.x)
        (rowInt a.y) (rowInt b.y)).det := by
  have he : sameEvent R 0 t a b =ᵐ[law (dualRates R)]
      {ω | ∀ i, localEvent R true t (rowInt a.x) (rowInt b.x) (rowInt a.y) (rowInt b.y) i ω} := by
    filter_upwards [DualInfimumProper.ae_dual_properGood R hA] with ω hω
    apply propext
    rw [sameEvent_iff hω 0 t le_rfl t.property a b]
    constructor
    · intro h i
      cases i with
      | inl i => exact h.1 i
      | inr i => exact h.2 i
    · intro h
      exact ⟨fun i => h (.inl i), fun i => h (.inr i)⟩
  rw [measureReal_def, measure_congr he, ← measureReal_def]
  apply localEvent_eq_det R hA true (sameRank n) t
  · intro f
    have hf (i : SameIndex n) : selectedStart true (rowInt a.x) (rowInt a.y) i (f i) = sameStart a f i := by
      cases i <;> rfl
    have hm := monotone_sameStart a f
    change Monotone (fun k => sameStart a f ((sameRank n).symm k)) at hm
    simpa only [hf] using hm
  · intro g
    have hg (i : SameIndex n) : selectedCutoff true (rowInt b.x) (rowInt b.y) i (g i) = sameCutoff b g i := by
      cases i <;> rfl
    have hm := monotone_sameCutoff b g
    change Monotone (fun k => sameCutoff b g ((sameRank n).symm k)) at hm
    simpa only [hg] using hm
  · simp
  · intro g _ i
    cases i with
    | inl i => exact sameCutoff_live b g (.inl i)
    | inr i => exact (b.y.val i).property

#print axioms upEvent_eq_det
#print axioms sameEvent_eq_det

end KM.Graphical.BlockFlowDifferencesEvents
