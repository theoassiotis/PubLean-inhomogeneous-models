module

public import KM.AlternatingGibbsPathMixture
public import KM.AlternatingBoxComparison
public import KM.RationalSafety
public import Mathlib.MeasureTheory.Constructions.Projective

/-! Whole evaluation-path equality for the actual bounded Gibbs projection,
and escape from a finite box through a closed horizon, controlled by the
highest coordinate of the actual original Doob process. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal NNReal
namespace KM.AlternatingGibbsHorizon
open GibbsState GibbsMarkovProjection AlternatingGibbsPathMixture

private theorem restrict_singleton_preimage {Θ α : Type*}
    (I : Finset ℝ≥0) {m : ℕ} (e : Fin (m+1) ≃o I)
    (Z : ℝ≥0 → Θ → α) (v : I → α) :
    (I.restrict ∘ (fun ω t => Z t ω)) ⁻¹' {v} =
      {ω | (fun j => Z (e j).val ω) = v ∘ e} := by
  ext ω
  change (fun i : I => Z i.val ω) = v ↔ (fun j => Z (e j).val ω) = v ∘ e
  constructor
  · intro he
    funext j
    exact congrFun he (e j)
  · intro he
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    exact congrFun he j

/-- On a countable-state evaluation product, equality of all chronological
point cylinders identifies the actual probability measures. -/
theorem evalLaw_eq_of_fdd {Ω Λ α : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Λ) [IsProbabilityMeasure ν]
    (X : ℝ≥0 → Ω → α) (Y : ℝ≥0 → Λ → α)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (h : ∀ (m : ℕ) (times : Fin (m+1) → ℝ≥0), Monotone times →
      ∀ (a : Fin (m+1) → α),
        μ {ω | (fun j => X (times j) ω) = a} =
          ν {ω | (fun j => Y (times j) ω) = a}) :
    μ.map (fun ω t => X t ω) = ν.map (fun ω t => Y t ω) := by
  let μ' := μ.map (fun ω t => X t ω)
  let ν' := ν.map (fun ω t => Y t ω)
  have hXm : Measurable (fun ω t => X t ω) := Measurable.of_eval hX
  have hYm : Measurable (fun ω t => Y t ω) := Measurable.of_eval hY
  let : IsProbabilityMeasure μ' := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ν' := (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).mpr inferInstance
  have hf (I : Finset ℝ≥0) : μ'.map I.restrict = ν'.map I.restrict := by
    dsimp only [μ', ν']
    rw [Measure.map_map (Finset.measurable_restrict _) hXm,
      Measure.map_map (Finset.measurable_restrict _) hYm]
    apply Measure.ext_of_singleton
    intro v
    rw [Measure.map_apply ((Finset.measurable_restrict _).comp hXm) (measurableSet_singleton v),
      Measure.map_apply ((Finset.measurable_restrict _).comp hYm) (measurableSet_singleton v)]
    by_cases hI : I = ∅
    · subst I
      have he (f : (∅ : Finset ℝ≥0) → α) : f = v := by
        funext i
        exact False.elim (Finset.notMem_empty i.val i.property)
      simp [Set.preimage, he]
    · obtain ⟨m, hcard⟩ := Nat.exists_eq_succ_of_ne_zero
        (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hI))
      let e : Fin (m+1) ≃o I := I.orderIsoOfFin hcard
      let times : Fin (m+1) → ℝ≥0 := fun j => (e j).val
      have hmono : Monotone times := fun _ _ hij => e.monotone hij
      rw [restrict_singleton_preimage I e X v, restrict_singleton_preimage I e Y v]
      exact h m times hmono (v ∘ e)
  change μ' = ν'
  apply ext_of_generate_finite (measurableCylinders (fun _ : ℝ≥0 => α))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro A hA
    obtain ⟨I,B,hB,rfl⟩ := (mem_measurableCylinders _).mp hA
    rw [MeasureTheory.cylinder,← Measure.map_apply (Finset.measurable_restrict _) hB,
      ← Measure.map_apply (Finset.measurable_restrict _) hB,hf]
  · exact measure_univ.trans measure_univ.symm

/-- Equality of the positive-time evaluation laws of the actual original
top process and the actual Doob path mixture with the same initial PMF. -/
theorem originalLaw_top_eval (E : BoundedPaths.Environment) (n : ℕ)
    (top : PMF (Chamber E.rates.lattice (n+1))) :
    (originalLaw E n top).map (fun ω (t : ℝ≥0) =>
      originalProjection E n (BoundedAlternating.process t ω)) =
    (topLaw E false n top).map (fun ω (t : ℝ≥0) => DoobPaths.process t ω) := by
  apply evalLaw_eq_of_fdd
  · intro t
    exact (measurable_of_countable (originalProjection E n)).comp
      (BoundedAlternating.process_measurable t)
  · exact fun t => DoobPaths.process_measurable E n t
  · exact fun _ times => originalLaw_fdd E n top times

/-- Equality of the positive-time evaluation laws for the dual top. -/
theorem dualLaw_top_eval (E : BoundedPaths.Environment) (n : ℕ)
    (top : PMF (Chamber E.rates.lattice (n+1))) :
    (dualLaw E n top).map (fun ω (t : ℝ≥0) =>
      dualProjection E n (BoundedAlternating.process t ω)) =
    (topLaw E true n top).map (fun ω (t : ℝ≥0) => DoobPaths.process t ω) := by
  apply evalLaw_eq_of_fdd
  · intro t
    exact (measurable_of_countable (dualProjection E n)).comp
      (BoundedAlternating.process_measurable t)
  · exact fun t => DoobPaths.process_measurable E n t
  · exact fun _ times => dualLaw_fdd E n top times

/-- Restriction of the actual original top measures to the full closed
initial segment, with both endpoints and all real intermediate times. -/
theorem originalLaw_top_horizon (E : BoundedPaths.Environment) (n : ℕ)
    (top : PMF (Chamber E.rates.lattice (n+1))) (T : ℝ≥0) :
    (originalLaw E n top).map (fun ω (t : Icc (0 : ℝ≥0) T) =>
      originalProjection E n (BoundedAlternating.process t.val ω)) =
    (topLaw E false n top).map (fun ω (t : Icc (0 : ℝ≥0) T) => DoobPaths.process t.val ω) := by
  let restrict : (ℝ≥0 → Chamber E.rates.lattice (n+1)) →
      (Icc (0 : ℝ≥0) T → Chamber E.rates.lattice (n+1)) := fun f t => f t.val
  have hrestrict : Measurable restrict := Measurable.of_eval fun t => measurable_pi_apply t.val
  have hX : Measurable (fun (ω : BoundedAlternating.Sample (2*n+1)) (t : ℝ≥0) =>
      originalProjection E n (BoundedAlternating.process t ω)) :=
    Measurable.of_eval fun t => (measurable_of_countable (originalProjection E n)).comp
      (BoundedAlternating.process_measurable t)
  have hY : Measurable (fun (ω : DoobPaths.Sample E n) (t : ℝ≥0) => DoobPaths.process t ω) :=
    Measurable.of_eval fun t => DoobPaths.process_measurable E n t
  change _ = _
  simpa only [Measure.map_map hrestrict hX, Measure.map_map hrestrict hY, restrict,
    Function.comp_def] using congrArg (fun μ : Measure (ℝ≥0 → Chamber E.rates.lattice (n+1)) =>
      μ.map restrict) (originalLaw_top_eval E n top)

/-- The highest real coordinate of a row is nondecreasing between adjacent
levels. The two inequalities implementing this use the two literal
interlacing orientations separately. -/
theorem adjacent_last_le (l : ℕ) (hl : 0 < l) (lower upper : ℕ → ℕ)
    (ha : Adjacent l lower upper) :
    lower (rowSize (l-1)-1) ≤ upper (rowSize l-1) := by
  unfold Adjacent at ha
  split_ifs at ha with hp
  · have hsize : rowSize (l-1) = rowSize l := by unfold rowSize; omega
    rw [hsize]
    exact (ha (rowSize l - 1) (by unfold rowSize; omega)).1
  · have hsize : rowSize (l-1) = l / 2 := by unfold rowSize; omega
    have eq : rowSize (l-1)-1+1 = rowSize l-1 := by unfold rowSize; omega
    exact ((ha (rowSize (l-1)-1) (by unfold rowSize; omega)).2.trans_le
      (by rw [eq])).le

/-- Every lower physical coordinate is bounded by the last particle of any
row above it. This keeps the alternating row counts in the induction. -/
theorem entry_le_row_last {d : ℕ} (a : State d) (ha : Admissible a)
    (l m i : ℕ) (hlm : l ≤ m) (hm : m < d) (hi : i < rowSize l) :
    entry a l i ≤ entry a m (rowSize m-1) := by
  have hbase : entry a l i ≤ entry a l (rowSize l-1) := by
    by_cases he : i = rowSize l-1
    · exact le_of_eq (congrArg (entry a l) he)
    · have hi' : i < rowSize l-1 := Nat.lt_of_le_of_ne (Nat.le_pred_of_lt hi) he
      have hlast : rowSize l-1 < rowSize l := by unfold rowSize; omega
      exact (ha.2.1 ⟨l, hlm.trans_lt hm⟩ i (rowSize l-1) hi' hlast).le
  induction m with
  | zero =>
    have he : l = 0 := Nat.eq_zero_of_le_zero hlm
    simpa only [he] using hbase
  | succ m ih =>
    by_cases he : l = m+1
    · simpa only [he] using hbase
    · have hprev : l ≤ m := by omega
      apply (ih hprev (by omega)).trans
      have hn := adjacent_last_le (m+1) (by omega) (entry a (m+1-1)) (entry a (m+1))
        (ha.2.2 (m+1) (by omega) hm)
      simpa only [Nat.add_sub_cancel] using hn

/-- For an admissible original-top array, box safety is exactly the bound
on the real last coordinate of its original top chamber. -/
theorem original_boxSafe_iff (E : BoundedPaths.Environment) (n B : ℕ)
    (a : State (2*n+1)) (ha : Admissible a) :
    AlternatingBoxComparison.boxSafe B a ↔
      ((originalProjection E n a).val (Fin.last n)).val.toNat ≤ B := by
  rw [originalProjection_coordinates E n a ha, originalSquareTop]
  have hlast : (Fin.last n).val = n := rfl
  rw [hlast]
  constructor
  · intro h
    simpa [entry, show 2*n < 2*n+1 by omega, show n < 2*n+1 by omega]
      using h ⟨2*n, by omega⟩ ⟨n, by omega⟩
  · intro h l i
    by_cases hi : i.val < rowSize l.val
    · have hle := entry_le_row_last a ha l.val (2*n) i.val (by omega) (by omega) hi
      have hsize : rowSize (2*n)-1 = n := by unfold rowSize; omega
      rw [hsize] at hle
      have he : entry a l.val i.val = a l i := by simp [entry, l.isLt, i.isLt]
      exact (he ▸ hle).trans h
    · rw [ha.1 l i (by omega)]
      exact Nat.zero_le B

/-- The countable evaluation test for safety until T uses rational times
strictly before T and tests the terminal time separately. -/
def evalSafety {α : Type*} (safe : α → Prop) (T : ℝ≥0) : Set (ℝ≥0 → α) :=
  {f | safe (f T) ∧ ∀ q : ℚ, 0 ≤ q → (q : ℝ) < T → safe (f (q : ℝ).toNNReal)}

theorem measurableSet_evalSafety {α : Type*} [MeasurableSpace α]
    (safe : α → Prop) (hsafe : MeasurableSet {a | safe a}) (T : ℝ≥0) :
    MeasurableSet (evalSafety safe T) := by
  unfold evalSafety
  rw [Set.ofPred_and, Set.ofPred_forall]
  refine (hsafe.preimage (measurable_pi_apply T)).inter (MeasurableSet.iInter fun q => ?_)
  by_cases h : 0 ≤ q ∧ (q : ℝ) < T
  · simp only [h.1, h.2, true_implies]
    exact hsafe.preimage (measurable_pi_apply (q : ℝ).toNNReal)
  · simp only [← and_imp, h, false_implies, Set.ofPred_true, MeasurableSet.univ]

theorem mem_evalSafety_iff {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (safe : α → Prop) (T : ℝ≥0) (f : ℝ → α) (hf : IsRightContinuous f) :
    (fun t : ℝ≥0 => f t) ∈ evalSafety safe T ↔ ∀ t : ℝ, 0 ≤ t → t ≤ T → safe (f t) := by
  rw [RationalSafety.safety_iff_rat f hf safe T T.2]
  unfold evalSafety
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right' ?_
  apply forall_congr'
  intro q
  have hq : 0 ≤ q ↔ 0 ≤ (q : ℝ) := by exact_mod_cast (Iff.rfl : 0 ≤ q ↔ 0 ≤ q)
  by_cases h : 0 ≤ q
  · simp only [h, Real.coe_toNNReal _ (hq.mp h), true_implies]
  · simp only [h, false_implies]

/-- Transfer arbitrary all-real-time safety probabilities through equality
of the nonnegative-time evaluation laws of right-continuous discrete paths. -/
theorem horizon_safety_eq {Ω Λ α : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [MeasurableSpace α] [TopologicalSpace α] [DiscreteTopology α]
    (μ : Measure Ω) (ν : Measure Λ) (X : ℝ → Ω → α) (Y : ℝ → Λ → α)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hXc : ∀ ω, IsRightContinuous (fun t => X t ω))
    (hYc : ∀ ω, IsRightContinuous (fun t => Y t ω))
    (hLaw : μ.map (fun ω (t : ℝ≥0) => X t ω) =
      ν.map (fun ω (t : ℝ≥0) => Y t ω))
    (T : ℝ≥0) (safe : α → Prop) (hsafe : MeasurableSet {a | safe a}) :
    μ {ω | ∀ t : ℝ, 0 ≤ t → t ≤ T → safe (X t ω)} =
      ν {ω | ∀ t : ℝ, 0 ≤ t → t ≤ T → safe (Y t ω)} := by
  have h := congrArg (fun η : Measure (ℝ≥0 → α) => η (evalSafety safe T)) hLaw
  have hmX : Measurable (fun (ω : Ω) (t : ℝ≥0) => X t ω) :=
    Measurable.of_eval fun t => hXm t
  have hmY : Measurable (fun (ω : Λ) (t : ℝ≥0) => Y t ω) :=
    Measurable.of_eval fun t => hYm t
  rw [Measure.map_apply hmX (measurableSet_evalSafety safe hsafe T),
    Measure.map_apply hmY (measurableSet_evalSafety safe hsafe T)] at h
  convert h using 2
  · ext ω
    exact (mem_evalSafety_iff safe T _ (hXc ω)).symm
  · ext ω
    exact (mem_evalSafety_iff safe T _ (hYc ω)).symm

/-- Under arbitrary Gibbs initialization of the bounded original-top array,
the entire box-safety event has the probability of the last particle of the
actual Doob top path staying within the same box for the closed horizon. -/
theorem originalLaw_boxSafety_eq (E : BoundedPaths.Environment) (n B : ℕ)
    (top : PMF (Chamber E.rates.lattice (n+1))) (T : ℝ≥0) :
    originalLaw E n top {ω | ∀ t : ℝ, 0 ≤ t → t ≤ T →
      AlternatingBoxComparison.boxSafe B (BoundedAlternating.process t ω)} =
    topLaw E false n top {ω | ∀ t : ℝ, 0 ≤ t → t ≤ T →
      ((DoobPaths.process t ω).val (Fin.last n)).val.toNat ≤ B} := by
  let safe (a : Chamber E.rates.lattice (n+1)) : Prop := (a.val (Fin.last n)).val.toNat ≤ B
  let X (t : ℝ) (ω : BoundedAlternating.Sample (2*n+1)) :=
    originalProjection E n (BoundedAlternating.process t ω)
  calc
    _ = originalLaw E n top {ω | ∀ t : ℝ, 0 ≤ t → t ≤ T → safe (X t ω)} := by
      apply measure_congr
      filter_upwards [originalLaw_ae_admissible E n top] with ω hω
      exact propext (forall_congr' fun t => imp_congr_right (fun _ =>
        imp_congr_right (fun _ => original_boxSafe_iff E n B _ (hω t))))
    _ = _ := by
      have hm (t : ℝ) : Measurable (X t) :=
        (measurable_of_countable (originalProjection E n)).comp
          (BoundedAlternating.process_measurable t)
      have hc (ω : BoundedAlternating.Sample (2*n+1)) : IsRightContinuous (fun t => X t ω) := by
        intro t
        exact (continuous_of_discreteTopology : Continuous (originalProjection E n)).continuousAt
          |>.comp_continuousWithinAt ((BoundedAlternating.process_cadlag ω).isRightContinuous t)
      exact horizon_safety_eq _ _ X DoobPaths.process hm (DoobPaths.process_measurable E n)
        hc (fun ω => (DoobPaths.process_cadlag ω).isRightContinuous)
        (originalLaw_top_eval E n top) T safe (Set.Countable.measurableSet (Set.to_countable _))

/-- The arbitrary fixed-top version of the closed-horizon box result uses
the actual single-start Doob path law. -/
theorem originalLaw_fixedTop_boxSafety_eq (E : BoundedPaths.Environment) (n B : ℕ)
    (z : Chamber E.rates.lattice (n+1)) (T : ℝ≥0) :
    originalLaw E n (PMF.pure z) {ω | ∀ t : ℝ, 0 ≤ t → t ≤ T →
      AlternatingBoxComparison.boxSafe B (BoundedAlternating.process t ω)} =
    DoobPaths.pathLaw E false n z {ω | ∀ t : ℝ, 0 ≤ t → t ≤ T →
      ((DoobPaths.process t ω).val (Fin.last n)).val.toNat ≤ B} := by
  rw [originalLaw_boxSafety_eq, topLaw_pure]

end KM.AlternatingGibbsHorizon
