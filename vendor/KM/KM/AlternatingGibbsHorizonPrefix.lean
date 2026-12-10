module

public import KM.AlternatingGibbsHorizon
public import KM.AlternatingTrace

/-! Whole bounded finite-prefix laws from deterministic admissible arrays,
with positive-atom comparison to original top Doob paths. All escape
events test the entire initial closed real-time segment. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal NNReal
namespace KM.AlternatingGibbsHorizonPrefix
open GibbsState GibbsTower GibbsMarkovProjection AlternatingProjectivity
open AlternatingGibbsPathMixture AlternatingGibbsHorizon

/-- The actual evaluation law from each admissible deterministic array is
projective in depth, at all nonnegative real times simultaneously. -/
theorem pathLaw_prefix_eval (E : BoundedPaths.Environment) {m n : ℕ} (h : m ≤ n)
    (a : State n) (ha : Admissible a) :
    (BoundedAlternating.pathLaw E a).map (fun ω (t : ℝ≥0) =>
      restrictState h (BoundedAlternating.process t ω)) =
    (BoundedAlternating.pathLaw E (restrictState h a)).map (fun ω (t : ℝ≥0) =>
      BoundedAlternating.process t ω) := by
  apply evalLaw_eq_of_fdd
  · intro t
    exact (measurable_of_countable (restrictState h)).comp (BoundedAlternating.process_measurable t)
  · exact fun t => BoundedAlternating.process_measurable t
  · exact fun _ times => AlternatingTrace.pathLaw_projected_fdd E h a ha times

theorem measurableSet_safe_horizon {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [TopologicalSpace α] [DiscreteTopology α]
    (safe : α → Prop) (hsafe : MeasurableSet {a | safe a}) (T : ℝ≥0)
    (X : ℝ → Ω → α) (hm : ∀ t, Measurable (X t))
    (hc : ∀ ω, IsRightContinuous (fun t => X t ω)) :
    MeasurableSet {ω | ∀ t : ℝ, 0 ≤ t → t ≤ T → safe (X t ω)} := by
  have he : {ω | ∀ t : ℝ, 0 ≤ t → t ≤ T → safe (X t ω)} =
      (fun ω (t : ℝ≥0) => X t ω) ⁻¹' evalSafety safe T := by
    ext ω
    exact (mem_evalSafety_iff safe T _ (hc ω)).symm
  rw [he]
  exact (Measurable.of_eval fun (t : ℝ≥0) => hm t) (measurableSet_evalSafety safe hsafe T)

/-- Closed-horizon box escape tests for actual bounded arrays. -/
def exitEvent {d : ℕ} (B : ℕ) (T : ℝ≥0) : Set (BoundedAlternating.Sample d) :=
  {ω | ∀ t : ℝ, 0 ≤ t → t ≤ T →
    AlternatingBoxComparison.boxSafe B (BoundedAlternating.process t ω)}ᶜ

/-- Closed-horizon upper bound failure of the actual Doob top path. -/
def topExitEvent (E : BoundedPaths.Environment) (n B : ℕ) (T : ℝ≥0) :
    Set (DoobPaths.Sample E n) :=
  {ω | ∀ t : ℝ, 0 ≤ t → t ≤ T →
    ((DoobPaths.process t ω).val (Fin.last n)).val.toNat ≤ B}ᶜ

theorem measurableSet_exitEvent {d : ℕ} (B : ℕ) (T : ℝ≥0) :
    MeasurableSet (exitEvent (d := d) B T) :=
  (measurableSet_safe_horizon (AlternatingBoxComparison.boxSafe B)
    (Set.to_countable _).measurableSet T BoundedAlternating.process
    BoundedAlternating.process_measurable (fun ω => (BoundedAlternating.process_cadlag ω).isRightContinuous)).compl

theorem measurableSet_topExitEvent (E : BoundedPaths.Environment) (n B : ℕ) (T : ℝ≥0) :
    MeasurableSet (topExitEvent E n B T) :=
  (measurableSet_safe_horizon (fun a : Chamber E.rates.lattice (n+1) =>
    (a.val (Fin.last n)).val.toNat ≤ B) (Set.to_countable _).measurableSet T DoobPaths.process
    (DoobPaths.process_measurable E n) (fun ω => (DoobPaths.process_cadlag ω).isRightContinuous)).compl

/-- The actual deterministic prefix cannot exit more frequently than the
full array, since its whole evaluation-path marginal is the prefix process. -/
theorem pathLaw_prefix_exit_le (E : BoundedPaths.Environment) {m n : ℕ} (h : m ≤ n)
    (a : State n) (ha : Admissible a) (B : ℕ) (T : ℝ≥0) :
    BoundedAlternating.pathLaw E (restrictState h a) (exitEvent B T) ≤
      BoundedAlternating.pathLaw E a (exitEvent B T) := by
  let X (t : ℝ) (ω : BoundedAlternating.Sample n) :=
    restrictState h (BoundedAlternating.process t ω)
  have hm (t : ℝ) : Measurable (X t) :=
    (measurable_of_countable (restrictState h)).comp (BoundedAlternating.process_measurable t)
  have hc (ω : BoundedAlternating.Sample n) : IsRightContinuous (fun t => X t ω) := by
    intro t
    exact (continuous_of_discreteTopology : Continuous (restrictState h)).continuousAt
      |>.comp_continuousWithinAt ((BoundedAlternating.process_cadlag ω).isRightContinuous t)
  let S : Set (BoundedAlternating.Sample n) := {ω | ∀ t : ℝ, 0 ≤ t → t ≤ T →
    AlternatingBoxComparison.boxSafe B (X t ω)}
  have hSm : MeasurableSet S :=
    measurableSet_safe_horizon _ (Set.to_countable _).measurableSet T X hm hc
  have hm' (t : ℝ) : Measurable (BoundedAlternating.process (d := m) t) :=
    BoundedAlternating.process_measurable t
  have hc' (ω : BoundedAlternating.Sample m) :=
    (BoundedAlternating.process_cadlag ω).isRightContinuous
  have hmass := horizon_safety_eq _ _ X BoundedAlternating.process hm hm' hc hc'
    (pathLaw_prefix_eval E h a ha) T (AlternatingBoxComparison.boxSafe B)
    (Set.to_countable _).measurableSet
  change BoundedAlternating.pathLaw E a S = _ at hmass
  have he : BoundedAlternating.pathLaw E (restrictState h a) (exitEvent B T) =
      BoundedAlternating.pathLaw E a Sᶜ := by
    have hmS : MeasurableSet {ω : BoundedAlternating.Sample m | ∀ t : ℝ,
        0 ≤ t → t ≤ T → AlternatingBoxComparison.boxSafe B (BoundedAlternating.process t ω)} := by
      simpa only [exitEvent, compl_compl] using (measurableSet_exitEvent (d := m) B T).compl
    unfold exitEvent
    rw [measure_compl hSm (measure_ne_top _ _), measure_compl hmS (measure_ne_top _ _),
      hmass, measure_univ, measure_univ]
  rw [he]
  apply measure_mono
  intro ω hω hs
  apply hω
  intro t h0 hT l i
  exact hs t h0 hT (Fin.castLE h l) (Fin.castLE h i)

/-- Any one component of the actual initial mixture controls a positive
weighted deterministic-start probability for each measurable event. -/
theorem mix_atom_mul_le {α Ω : Type*} [MeasurableSpace Ω] (p : PMF α)
    (path : α → Measure Ω) {S : Set Ω} (hS : MeasurableSet S) (a : α) :
    p a * path a S ≤ mix p path S := by
  rw [mix_apply _ _ hS]
  exact ENNReal.le_tsum (f := fun b => p b * path b S) a

/-- At every admissible deterministic array the Gibbs law with its own
fixed original top row has a positive atom at that array. -/
theorem original_fixedTop_atom_pos (E : BoundedPaths.Environment) (n : ℕ)
    (a : State (2*n+1)) (ha : Admissible a) :
    0 < originalStateLaw E.positive E.halfLine n (PMF.pure (originalProjection E n a)) a := by
  let p := originalOfAdmissible E.rates E.halfLine n a ha
  have hp := originalState_originalOfAdmissible E.rates E.halfLine n a ha
  have hpA : OriginalAdmissible E.rates n p :=
    (originalState_admissible_iff E.rates E.halfLine n p).mp (hp ▸ ha)
  have ht := originalProjection_encoded E n p (hp ▸ ha)
  rw [← hp, ht, originalStateLaw_apply, PMF.pure_apply_self, one_mul]
  exact pos_iff_ne_zero.mpr ((originalWeight_ne_zero_iff E.positive E.halfLine n p).mpr hpA)

/-- The fixed original top Doob process gives the probability of box exit
for the actual Gibbs-initialized array. -/
theorem originalLaw_fixedTop_exit_eq (E : BoundedPaths.Environment) (n B : ℕ)
    (z : Chamber E.rates.lattice (n+1)) (T : ℝ≥0) :
    originalLaw E n (PMF.pure z) (exitEvent B T) =
      DoobPaths.pathLaw E false n z (topExitEvent E n B T) := by
  have hmS : MeasurableSet {ω : BoundedAlternating.Sample (2*n+1) | ∀ t : ℝ,
      0 ≤ t → t ≤ T → AlternatingBoxComparison.boxSafe B (BoundedAlternating.process t ω)} := by
    simpa only [exitEvent, compl_compl] using (measurableSet_exitEvent (d := 2*n+1) B T).compl
  have hmT : MeasurableSet {ω : DoobPaths.Sample E n | ∀ t : ℝ,
      0 ≤ t → t ≤ T → ((DoobPaths.process t ω).val (Fin.last n)).val.toNat ≤ B} := by
    simpa only [topExitEvent, compl_compl] using (measurableSet_topExitEvent E n B T).compl
  unfold exitEvent topExitEvent
  rw [measure_compl hmS (measure_ne_top _ _), measure_compl hmT (measure_ne_top _ _),
    originalLaw_fixedTop_boxSafety_eq E n B z T, measure_univ, measure_univ]

/-- The full Gibbs atom controls every deterministic prefix of the fixed
original-top state. The actual positive weight is retained explicitly. -/
theorem prefix_exit_mul_gibbs_atom_le (E : BoundedPaths.Environment) (n B : ℕ)
    {m : ℕ} (h : m ≤ 2*n+1) (a : State (2*n+1)) (ha : Admissible a) (T : ℝ≥0) :
    originalStateLaw E.positive E.halfLine n (PMF.pure (originalProjection E n a)) a *
      BoundedAlternating.pathLaw E (restrictState h a) (exitEvent B T) ≤
    DoobPaths.pathLaw E false n (originalProjection E n a) (topExitEvent E n B T) := by
  rw [← originalLaw_fixedTop_exit_eq]
  refine (mul_le_mul_right (pathLaw_prefix_exit_le E h a ha B T) _).trans ?_
  exact mix_atom_mul_le _ _ (measurableSet_exitEvent B T) a

/-- Append an original row to the actual dual top of a positive even-depth
square. The new row copies that dual row and appends the successor of its
last integer site. -/
def extendEven (n : ℕ) (a : State (2*(n+1))) : State (2*(n+1)+1) :=
  let w : Fin (n+1) → ℕ := fun i => entry a (2*n+1) i.val
  let v : Fin (n+2) → ℕ := Fin.snoc w (w (Fin.last n)+1)
  stack a (fun i => v (Fin.cast (rowSize_even (n+1)) i))

theorem restrict_extendEven (n : ℕ) (a : State (2*(n+1))) :
    restrictState (Nat.le_succ (2*(n+1))) (extendEven n a) = a := by
  funext l i
  simp [extendEven, restrictState, stack, l.isLt, i.isLt]

theorem extendEven_admissible (n : ℕ) (a : State (2*(n+1))) (ha : Admissible a) :
    Admissible (extendEven n a) := by
  let w : Fin (n+1) → ℕ := fun i => entry a (2*n+1) i.val
  let v : Fin (n+2) → ℕ := Fin.snoc w (w (Fin.last n)+1)
  have hw : StrictMono w := by
    intro i j hij
    exact ha.2.1 ⟨2*n+1, by omega⟩ i.val j.val hij (by simpa only [rowSize_odd] using j.isLt)
  have hv : StrictMono v := by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact (lt_irrefl _ hij).elim
      | cast i =>
        simp only [v,Fin.snoc_castSucc,Fin.snoc_last]
        exact lt_of_le_of_lt (hw.monotone (Fin.le_last i)) (Nat.lt_succ_self _)
    | cast j =>
      induction i using Fin.lastCases with
      | last => have h := Fin.le_last j.castSucc; exact (not_lt_of_ge h hij).elim
      | cast i => simpa only [v, Fin.snoc_castSucc] using hw (Fin.castSucc_lt_castSucc_iff.mp hij)
  apply (stack_admissible_iff _ _).mpr
  refine ⟨ha, fun _ _ hij => hv (Fin.cast_lt_cast (rowSize_even (n+1)) |>.mpr hij), ?_⟩
  intro _
  simp only [Adjacent, show (2*(n+1))%2 ≠ 1 by omega, ite_false,
    show 2*(n+1)-1 = 2*n+1 by omega, rowSize_odd]
  intro i hi
  have hp (j : ℕ) (hj : j < n+2) :
      paddedRow (fun (k : Fin (rowSize (2*(n+1)))) =>
        v (Fin.cast (rowSize_even (n+1)) k)) j = v ⟨j,hj⟩ := by
    have hj' : j < rowSize (2*(n+1)) := by simpa only [rowSize_even] using hj
    unfold paddedRow
    rw [dite_eq_left hj']
    rfl
  have hvi : v ⟨i, by omega⟩ = w ⟨i,hi⟩ := by
    change v (Fin.castSucc (⟨i,hi⟩ : Fin (n+1))) = w ⟨i,hi⟩
    simp only [v, Fin.snoc_castSucc]
  constructor
  · rw [hp i (by omega), hvi]
  · rw [hp (i+1) (by omega), ← show w ⟨i,hi⟩ = entry a (2*n+1) i from rfl, ← hvi]
    exact hv (show (⟨i, _⟩ : Fin (n+2)) < ⟨i+1, _⟩ by exact Nat.lt_succ_self i)

/-- Every admissible finite state is an actual prefix of a deterministic
admissible original-top square, including the empty prefix. -/
theorem exists_original_extension {d : ℕ} (a : State d) (ha : Admissible a) :
    ∃ n : ℕ, ∃ h : d ≤ 2*n+1, ∃ a' : State (2*n+1), Admissible a' ∧ restrictState h a' = a := by
  by_cases h : d = 0
  · subst d
    exact ⟨0,by omega,packed 1,BoundedAlternating.packed_admissible 1, Subsingleton.elim _ _⟩
  · rcases Nat.mod_two_eq_zero_or_one d with heven | hodd
    · have hsize : d = 2*(d/2-1+1) := by omega
      generalize hn : d/2-1 = n at hsize
      subst d
      exact ⟨n+1,Nat.le_succ _,extendEven n a,extendEven_admissible n a ha,restrict_extendEven n a⟩
    · have hsize : d = 2*(d/2)+1 := by omega
      generalize hn : d/2 = n at hsize
      subst d
      refine ⟨n, le_rfl, a, ha, ?_⟩
      rfl

end KM.AlternatingGibbsHorizonPrefix
