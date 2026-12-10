module

public import KM.Graphical.CoalescingCDF

/-! Weakly ordered start and threshold rows for the same graphical CDF
drawn on the same clock field. In the lower formula all starts are live
and the thresholds may be signed. In the upper formula the thresholds
are live and a negative half-line start is fixed, in particular −1.
These are the boundary conventions needed for the block finite differences. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.CoalescingCDFWeak
open InfiniteFlow CoalescingCDF CoalescingCDFAlgebra CoalescingCDFMoments
open BlockKernels

/-- The actual shared endpoint map, allowing repeated or inactive integer
starting sites. -/
def rawEndpoints (R : Rates) (dual : Bool) {n : ℕ} (x : Fin n → ℤ)
    (t : ℝ) (ω : Sample) : Fin n → ℤ :=
  fun i => flow (activeRates R dual) 0 t (x i) ω

theorem measurable_rawEndpoints (R : Rates) (dual : Bool) {n : ℕ}
    (x : Fin n → ℤ) (t : ℝ) : Measurable (rawEndpoints R dual x t) :=
  Measurable.of_eval fun i => flow_measurable _ 0 t (x i)

theorem ae_rawEndpoints_monotone (R : Rates) (hR : AdmissibleRates R)
    (dual : Bool) {n : ℕ} {x : Fin n → ℤ} (hx : Monotone x) (t : ℝ) :
    ∀ᵐ ω ∂law (activeRates R dual), Monotone (rawEndpoints R dual x t ω) := by
  filter_upwards [AdmissibleCoalescingLaw.ae_active_nonnegativeGood R hR dual] with ω hω
  exact (NaturalNonnegativeFlow.flow_monotone hω 0 le_rfl t).comp hx

theorem duplicate_of_not_strictMono {n : ℕ} {x : Fin n → ℤ}
    (hx : Monotone x) (hs : ¬ StrictMono x) :
    ∃ i j : Fin n, i ≠ j ∧ x i = x j := by
  have hn : ¬ Function.Injective x := fun hi => hs (hx.strictMono_of_injective hi)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i, j, heq, hne⟩ := hn
  exact ⟨i, j, hne, heq⟩

theorem cumulativeInt_lower_offLive (R : Rates) (dual : Bool) (t : ℝ)
    (x y : ℤ) (hy : ¬ InLattice R.lattice y) :
    cumulativeInt R dual false t x y = 0 := by
  classical
  have hL : R.lattice ≠ .bilateral := fun h => hy (Or.inl h)
  have hneg : y < 0 := lt_of_not_ge (fun h => hy (Or.inr h))
  have hall (z : Site R.lattice) : ¬ z.val ≤ y :=
    not_le_of_gt (hneg.trans_le (z.property.resolve_left hL))
  simp [cumulativeInt, cumulativeMass, hall]

/-- Each ordered subminor expectation with weak endpoints has the same
literal cumulative kernel, including all boundary cases used by the shifts.
Repeated labels give identical rows or columns in the uncorrected minor. -/
theorem integral_indicator_det_weak (R : Rates) (hR : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x y : Fin n → ℤ) (hx : Monotone x) (hy : Monotone y)
    (hxl : dual = false → ∀ i, InLattice R.lattice (x i))
    (hyl : dual = true → ∀ j, InLattice R.lattice (y j)) (t : ℝ≥0) :
    (∫ ω, (indicatorMatrix dual (rawEndpoints R dual x t ω) y).det
      ∂law (activeRates R dual)) =
      (Matrix.of fun i j : Fin n => cumulativeInt R dual dual t (x i) (y j)).det := by
  classical
  let μ := law (activeRates R dual)
  let A : Sample → Matrix (Fin n) (Fin n) ℝ :=
    fun ω => indicatorMatrix dual (rawEndpoints R dual x t ω) y
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j : Fin n => cumulativeInt R dual dual t (x i) (y j)
  change (∫ ω, (A ω).det ∂μ) = B.det
  by_cases hxs : StrictMono x
  · by_cases hys : StrictMono y
    · by_cases hX : ∀ i, InLattice R.lattice (x i)
      · by_cases hY : ∀ j, InLattice R.lattice (y j)
        · exact integral_indicator_det R hR dual
            (liveChamber R x ⟨hxs, hX⟩) (liveChamber R y ⟨hys, hY⟩) t
        · obtain ⟨j, hj⟩ := not_forall.mp hY
          cases dual with
          | true => exact (hj (hyl rfl j)).elim
          | false =>
            have hB : B.det = 0 := by
              apply Matrix.det_eq_zero_of_column_eq_zero j
              exact fun i => cumulativeInt_lower_offLive R false t (x i) (y j) hj
            rw [hB]
            apply integral_eq_zero_of_ae
            filter_upwards [ae_original_endpoints_live R hR (liveChamber R x ⟨hxs, hX⟩) t]
              with ω hω
            apply Matrix.det_eq_zero_of_column_eq_zero j
            intro i
            have hL : R.lattice ≠ .bilateral := fun h => hj (Or.inl h)
            have hyneg : y j < 0 := lt_of_not_ge (fun h => hj (Or.inr h))
            have hpos : 0 ≤ rawEndpoints R false x t ω i := (hω i).resolve_left hL
            simp [A, indicatorMatrix, tailIndicator, not_le_of_gt (hyneg.trans_le hpos)]
      · obtain ⟨i, hi⟩ := not_forall.mp hX
        cases dual with
        | false => exact (hi (hxl rfl i)).elim
        | true =>
          have hB : B.det = 0 := by
            apply Matrix.det_eq_zero_of_row_eq_zero i
            intro j
            simp [B, cumulativeInt, hi]
          rw [hB]
          apply integral_eq_zero_of_ae
          filter_upwards with ω
          apply Matrix.det_eq_zero_of_row_eq_zero i
          intro j
          have hL : R.lattice ≠ .bilateral := fun h => hi (Or.inl h)
          have hHalf : R.lattice = .halfLine := by cases h : R.lattice <;> simp_all
          have hneg : x i < 0 := lt_of_not_ge (fun h => hi (Or.inr h))
          have hpos : 0 ≤ y j := (hyl rfl j).resolve_left hL
          have he : rawEndpoints R true x t ω i = x i :=
            NaturalNonnegativeFlow.flow_negative_fixed (activeRates R true) hHalf ω 0 t _ hneg
          simp [A, indicatorMatrix, tailIndicator, he, not_le_of_gt (hneg.trans_le hpos)]
    · obtain ⟨j, k, hjk, he⟩ := duplicate_of_not_strictMono hy hys
      have hB : B.det = 0 :=
        Matrix.det_zero_of_column_eq hjk (fun i => by simp [B, he])
      rw [hB]
      apply integral_eq_zero_of_ae
      filter_upwards with ω
      exact Matrix.det_zero_of_column_eq hjk (fun i => by simp [A, indicatorMatrix, he])
  · obtain ⟨i, k, hik, he⟩ := duplicate_of_not_strictMono hx hxs
    have hB : B.det = 0 :=
      Matrix.det_zero_of_row_eq hik (funext fun j => by simp [B, he])
    rw [hB]
    apply integral_eq_zero_of_ae
    filter_upwards with ω
    exact Matrix.det_zero_of_row_eq hik (funext fun j =>
      by simp [A, indicatorMatrix, rawEndpoints, he])

/-- Weakly ordered version of the two source joint endpoint determinants.
This retains the exact strict triangular convention in coinciding sectors. -/
theorem distribution_formula_weak (R : Rates) (hR : AdmissibleRates R) (dual : Bool)
    {n : ℕ} (x y : Fin n → ℤ) (hx : Monotone x) (hy : Monotone y)
    (hxl : dual = false → ∀ i, InLattice R.lattice (x i))
    (hyl : dual = true → ∀ j, InLattice R.lattice (y j)) (t : ℝ≥0) :
    (law (activeRates R dual)).real
      {ω | ∀ i, if dual then y i ≤ rawEndpoints R dual x t ω i
                   else rawEndpoints R dual x t ω i ≤ y i} =
      (Matrix.of fun i j : Fin n => cumulativeInt R dual dual t (x i) (y j) -
        correction dual i j).det := by
  classical
  let μ := law (activeRates R dual)
  let Q : Set Sample := {ω | ∀ i, if dual then y i ≤ rawEndpoints R dual x t ω i
    else rawEndpoints R dual x t ω i ≤ y i}
  have hQ : MeasurableSet Q :=
    (measurable_rawEndpoints R dual x t) ((Set.to_countable
      {z : Fin n → ℤ | ∀ i, if dual then y i ≤ z i else z i ≤ y i}).measurableSet)
  let A : Sample → Matrix (Fin n) (Fin n) ℝ := fun ω =>
    indicatorMatrix dual (rawEndpoints R dual x t ω) y
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j : Fin n => cumulativeInt R dual dual t (x i) (y j)
  let C : Matrix (Fin n) (Fin n) ℝ := fun i j => -correction dual i j
  have hint : (∫ ω, (A ω + C).det ∂μ) = (B + C).det := by
    apply integral_corrected_det μ A B C
    · intro i j
      exact (measurable_of_countable fun z => tailIndicator dual z (y j)).comp
        (flow_measurable _ 0 t (x i))
    · exact fun ω i j => norm_tailIndicator_le_one _ _ _
    · intro i j
      simpa [C] using norm_correction_le_one dual i j
    · intro m e f he hf
      exact integral_indicator_det_weak R hR dual (x ∘ e) (y ∘ f)
        (hx.comp he.monotone) (hy.comp hf.monotone) (fun h i => hxl h (e i))
        (fun h j => hyl h (f j)) t
  have hInd : ∀ᵐ ω ∂μ, (A ω + C).det = Q.indicator (fun _ => (1 : ℝ)) ω := by
    filter_upwards [ae_rawEndpoints_monotone R hR dual hx t] with ω hω
    have he : A ω + C = correctedMatrix dual (rawEndpoints R dual x t ω) y := by
      ext i j
      change indicatorMatrix dual (rawEndpoints R dual x t ω) y i j + -correction dual i j = _
      exact (sub_eq_add_neg _ _).symm
    rw [he]
    cases dual
    · rw [det_corrected_lower _ _ hω hy]
      simp [Q, Set.indicator]
    · rw [det_corrected_upper _ _ hω hy]
      simp [Q, Set.indicator]
  have hI := (integral_congr_ae hInd).trans (integral_indicator_one hQ)
  have hBC : B + C = Matrix.of fun i j : Fin n =>
      cumulativeInt R dual dual t (x i) (y j) - correction dual i j := by
    ext i j
    change cumulativeInt R dual dual t (x i) (y j) + -correction dual i j = _
    exact (sub_eq_add_neg _ _).symm
  rw [← hBC, ← hint, hI]

/-- Weak lower joint CDF with live starting sites. Thresholds may lie below
the half-line wall. -/
theorem lower_weak (R : Rates) (hR : AdmissibleRates R) {n : ℕ}
    (x y : Fin n → ℤ) (hx : Monotone x) (hy : Monotone y)
    (hlive : ∀ i, InLattice R.lattice (x i)) (t : ℝ≥0) :
    (law R).real {ω | ∀ i, flow R 0 t (x i) ω ≤ y i} =
      (Matrix.of fun i j : Fin n => cumulativeInt R false false t (x i) (y j) -
        (if i < j then 1 else 0)).det := by
  simpa [activeRates, rawEndpoints, correction] using
    distribution_formula_weak R hR false x y hx hy (fun _ => hlive) (by simp) t

/-- Weak upper joint tail with live thresholds. Negative half-line starts
include the fixed dual cemetery. -/
theorem upper_weak (R : Rates) (hR : AdmissibleRates R) {n : ℕ}
    (x y : Fin n → ℤ) (hx : Monotone x) (hy : Monotone y)
    (hlive : ∀ j, InLattice R.lattice (y j)) (t : ℝ≥0) :
    (law (dualRates R)).real {ω | ∀ i, y i ≤ flow (dualRates R) 0 t (x i) ω} =
      (Matrix.of fun i j : Fin n => cumulativeInt R true true t (x i) (y j) -
        (if j < i then 1 else 0)).det := by
  simpa [activeRates, rawEndpoints, correction] using
    distribution_formula_weak R hR true x y hx hy (by simp) (fun _ => hlive) t

#print axioms integral_indicator_det_weak
#print axioms lower_weak
#print axioms upper_weak

end KM.Graphical.CoalescingCDFWeak
