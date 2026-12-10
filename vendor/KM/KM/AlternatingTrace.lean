module

public import KM.AlternatingProjectivity
public import KM.ProjectiveTrace
public import KM.SupportedLumping
public import DetStructures.MarkovFunctions
public import KM.DiscreteCadlagOscillation
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Data.Finset.Sort

                                                                           
                                                               
                                                      
                                                                          
                                                                                 
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators NNReal
namespace KM.AlternatingTrace
open BoundedAlternating AlternatingProjectivity
abbrev Trace := ProjectiveTrace.Trace

def traceOfSample {d : ℕ} (ω : Sample d) : Trace d :=
  fun q => process (q : ℝ) ω

theorem measurable_traceOfSample (d : ℕ) : Measurable (@traceOfSample d) :=
  Measurable.of_eval (fun q => process_measurable (q : ℝ))

def finiteTraceMeasure (E : Environment) (d : ℕ) : Measure (Trace d) :=
  (pathLaw E (KM.packed d)).map traceOfSample

instance finiteTraceMeasure_probability (E : Environment) (d : ℕ) :
    IsProbabilityMeasure (finiteTraceMeasure E d) :=
  inferInstanceAs (IsProbabilityMeasure ((pathLaw E (KM.packed d)).map traceOfSample))

theorem timeState_nonpositive {α : Type*} (ω : DetStructures.Path.Sample α)
    {t : ℝ} (ht : t ≤ 0) : DetStructures.Path.timeState t ω = ω.2 0 := by
  by_cases hG : DetStructures.Path.Clock.GoodClock ω.1
  · simp only [DetStructures.Path.timeState, ite_eq_left hG,
      DetStructures.Path.Clock.count_nonpositive hG ht]
  · simp [DetStructures.Path.timeState, hG]

theorem timeState_max_zero {α : Type*} (ω : DetStructures.Path.Sample α) (t : ℝ) :
    DetStructures.Path.timeState (max t 0) ω = DetStructures.Path.timeState t ω := by
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht]
  · rw [max_eq_right (le_of_not_ge ht), DetStructures.Path.timeState_zero,
      timeState_nonpositive ω (le_of_not_ge ht)]

/-- Ordered cylinders, with arbitrary rational times, determine the law. -/
theorem traceMeasure_ext {d : ℕ} {μ ν : Measure (Trace d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (k : ℕ) (times : Fin (k + 1) → ℚ), Monotone times →
      ∀ a : Fin (k + 1) → KM.State d,
        μ {v | (fun j => v (times j)) = a} = ν {v | (fun j => v (times j)) = a}) :
    μ = ν := by
  apply IsProjectiveLimit.unique (P := fun I : Finset ℚ => ν.map I.restrict) ?_
    (fun _ => rfl)
  intro I
  by_cases hI : I.Nonempty
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hI)
    let e : Fin (k + 1) ≃o I := I.orderIsoOfFin hk
    let times : Fin (k + 1) → ℚ := fun j => (e j).val
    have hmono : Monotone times := fun _ _ hij => e.monotone hij
    let obs : Trace d → (Fin (k + 1) → KM.State d) := fun v j => v (times j)
    have hobs : Measurable obs := Measurable.of_eval fun j => measurable_pi_apply _
    have hm : μ.map obs = ν.map obs := by
      apply Measure.ext_of_singleton
      intro a
      rw [Measure.map_apply hobs (measurableSet_singleton a),
        Measure.map_apply hobs (measurableSet_singleton a)]
      exact h k times hmono a
    let inv : (Fin (k + 1) → KM.State d) → (I → KM.State d) := fun a q => a (e.symm q)
    have hinv : Measurable inv := Measurable.of_eval fun q => measurable_pi_apply _
    have hi : inv ∘ obs = I.restrict := by
      funext v q
      simp [inv, obs, times]
    change μ.map I.restrict = ν.map I.restrict
    rw [← hi, ← Measure.map_map hinv hobs, ← Measure.map_map hinv hobs, hm]
  · have : IsEmpty I := ⟨fun q => hI ⟨q.val, q.property⟩⟩
    apply Measure.ext_of_singleton
    intro a
    have he : ({a} : Set (I → KM.State d)) = Set.univ := Set.eq_univ_of_forall fun b =>
      Set.mem_singleton_iff.mpr (Subsingleton.elim b a)
    simp [he]

/-- The two finite-square restriction definitions agree when the cut is below
the source depth, including all square dummy coordinates. -/
theorem projectState_eq_restrict {m n : ℕ} (h : m ≤ n) (a : KM.State n) :
    ProjectiveTrace.projectState m a = restrictState h a := by
  funext l i
  simp [ProjectiveTrace.projectState, restrictState, KM.entry,
    lt_of_lt_of_le l.isLt h, lt_of_lt_of_le i.isLt h]
  rfl

theorem kernel_countingProbability (E : Environment) (d : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (a : KM.State d) : DetStructures.CountingProbability (BoundedAlternating.kernel E d t a) :=
  DetStructures.poissonEvolution_countingProbability (holding_countingProbability E)
    (clock E d) t (mul_nonneg (clock_pos E d).le ht) a

theorem kernel_admissible_support (E : Environment) {d : ℕ} (t : ℝ)
    (a b : KM.State d) (ha : KM.Admissible a) (hb : ¬ KM.Admissible b) :
    BoundedAlternating.kernel E d t a b = 0 :=
  DetStructures.poissonEvolution_invariant_support
    (fun x y hx hy => holding_zero_of_not_admissible E x y hx hy)
    (clock E d) t a b ha hb

theorem kernel_projection_hasSum (E : Environment) {m n : ℕ} (h : m ≤ n)
    (t : ℝ) (ht : 0 ≤ t) (a : KM.State n) (ha : KM.Admissible a) (b : KM.State m) :
    HasSum (fun a' : KM.State n =>
      if restrictState h a' = b then BoundedAlternating.kernel E n t a a' else 0)
      (BoundedAlternating.kernel E m t (restrictState h a) b) := by
  have hp := kernel_countingProbability E n t ht a
  have hs : Summable (fun a' : KM.State n =>
      if restrictState h a' = b then BoundedAlternating.kernel E n t a a' else 0) :=
    Summable.of_nonneg_of_le (fun z => by split_ifs <;> first | exact hp.1 z | exact le_rfl)
      (fun z => by split_ifs <;> first | exact le_rfl | exact hp.1 z) hp.2.1
  have he := kernel_projection E h t ht a ha b
  have ht' := hs.hasSum
  convert ht' using 1
  symm
  convert he using 1
  unfold DetStructures.countingPushforward
  apply tsum_congr
  intro z
  split_ifs <;> rfl

private theorem projected_fdd_of_hasSum (E : Environment) {m n : ℕ} (h : m ≤ n)
    (x : KM.State n) {k : ℕ} (times : Fin (k + 1) → ℝ≥0) (hmono : Monotone times)
    (b : Fin (k + 1) → KM.State m)
    (hs : HasSum (fun a : Fin (k + 1) → KM.State n =>
      if (fun j => restrictState h (a j)) = b then
        DetStructures.fdd (BoundedAlternating.kernel E n) (DetStructures.delta x)
          (fun j => (times j : ℝ)) a else 0)
      (DetStructures.fdd (BoundedAlternating.kernel E m)
        (DetStructures.delta (restrictState h x)) (fun j => (times j : ℝ)) b)) :
    pathLaw E x {ω | (fun j => restrictState h (process (times j) ω)) = b} =
      pathLaw E (restrictState h x) {ω | (fun j => process (times j) ω) = b} := by
  let obs : Sample n → (Fin (k + 1) → KM.State n) := fun ω j => process (times j) ω
  have hobs : Measurable obs := Measurable.of_eval fun j => process_measurable _
  let π : (Fin (k + 1) → KM.State n) → (Fin (k + 1) → KM.State m) :=
    fun a j => restrictState h (a j)
  have hπ : Measurable π := measurable_of_countable _
  let S : Set (Fin (k + 1) → KM.State n) := π ⁻¹' {b}
  have hS : MeasurableSet S := hπ (measurableSet_singleton b)
  have hd (a : Fin (k + 1) → KM.State n) :
      ((pathLaw E x).map obs) {a} = ENNReal.ofReal
        (DetStructures.fdd (BoundedAlternating.kernel E n) (DetStructures.delta x)
          (fun j => (times j : ℝ)) a) := by
    rw [Measure.map_apply hobs (measurableSet_singleton a)]
    exact pathLaw_fdd E x times hmono a
  have hfiltered : ∀ a : Fin (k + 1) → KM.State n,
      0 ≤ if π a = b then DetStructures.fdd (BoundedAlternating.kernel E n)
        (DetStructures.delta x) (fun j => (times j : ℝ)) a else 0 := by
    intro a
    split_ifs
    · exact (DetStructures.MarkovFunctions.fdd_countingProbability
        (BoundedAlternating.kernel E n) (kernel_countingProbability E n)
        (DetStructures.delta_countingProbability x) k (fun j => (times j : ℝ))
        (fun j => (times j).coe_nonneg) (fun _ _ hij => hmono hij)).1 a
    · exact le_rfl
  calc
    _ = ((pathLaw E x).map obs) S := by rw [Measure.map_apply hobs hS]; rfl
    _ = ∑' a, S.indicator (fun a => ((pathLaw E x).map obs) {a}) a :=
      (Measure.tsum_indicator_apply_singleton _ S hS).symm
    _ = ∑' a, ENNReal.ofReal (if π a = b then
        DetStructures.fdd (BoundedAlternating.kernel E n) (DetStructures.delta x)
          (fun j => (times j : ℝ)) a else 0) := by
      apply tsum_congr
      intro a
      by_cases ha : π a = b <;> simp [S, ha, hd]
    _ = ENNReal.ofReal (DetStructures.fdd (BoundedAlternating.kernel E m)
        (DetStructures.delta (restrictState h x)) (fun j => (times j : ℝ)) b) := by
      have hs' : HasSum (fun a : Fin (k + 1) → KM.State n =>
          if π a = b then DetStructures.fdd (BoundedAlternating.kernel E n)
            (DetStructures.delta x) (fun j => (times j : ℝ)) a else 0)
          (DetStructures.fdd (BoundedAlternating.kernel E m)
            (DetStructures.delta (restrictState h x)) (fun j => (times j : ℝ)) b) := by
        exact hs
      rw [← ENNReal.ofReal_tsum_of_nonneg hfiltered hs'.summable, hs'.tsum_eq]
    _ = _ := (pathLaw_fdd E (restrictState h x) times hmono b).symm

/-- Full projected finite-dimensional laws, from every admissible initial
state, including positive first times and repeated observation times. -/
theorem pathLaw_projected_fdd (E : Environment) {m n : ℕ} (h : m ≤ n)
    (x : KM.State n) (hx : KM.Admissible x) {k : ℕ}
    (times : Fin (k + 1) → ℝ≥0) (hmono : Monotone times)
    (b : Fin (k + 1) → KM.State m) :
    pathLaw E x {ω | (fun j => restrictState h (process (times j) ω)) = b} =
      pathLaw E (restrictState h x) {ω | (fun j => process (times j) ω) = b} := by
  have hνA : ∀ a : KM.State n, ¬ KM.Admissible a → DetStructures.delta x a = 0 := by
    intro a ha
    have hne : x ≠ a := fun he => ha (he ▸ hx)
    simp [DetStructures.delta, hne]
  have hs := SupportedLumping.fdd_projection_lumping_hasSum_on (restrictState h)
    KM.Admissible (BoundedAlternating.kernel E n) (BoundedAlternating.kernel E m)
    (kernel_countingProbability E n) (kernel_countingProbability E m)
    (fun t ht a b ha hb => kernel_admissible_support E t a b ha hb)
    (fun t ht a ha b => by
      convert kernel_projection_hasSum E h t ht a ha b using 1
      funext a'
      split_ifs <;> rfl)
    (DetStructures.delta_countingProbability x) hνA k (fun j => (times j : ℝ))
    (fun j => (times j).coe_nonneg) (fun _ _ hij => hmono hij) b
  have hdelta : DetStructures.countingPushforward (restrictState h) (DetStructures.delta x) =
      DetStructures.delta (restrictState h x) := by
    funext a
    exact DetStructures.countingPushforward_delta _ _ _
  rw [hdelta] at hs
  apply projected_fdd_of_hasSum E h x times hmono b
  convert hs using 1
  funext a
  split_ifs <;> rfl

def traceRestrict {m n : ℕ} (h : m ≤ n) (v : Trace n) : Trace m :=
  fun q => restrictState h (v q)

theorem measurable_traceRestrict {m n : ℕ} (h : m ≤ n) :
    Measurable (traceRestrict h) :=
  Measurable.of_eval fun q => (measurable_of_countable (restrictState h)).comp
    (measurable_pi_apply q)

private theorem traceMeasure_project_of_fdd (E : Environment) {m n : ℕ} (h : m ≤ n)
    (hproj : ∀ {k : ℕ} (times : Fin (k + 1) → ℝ≥0), Monotone times →
      ∀ b : Fin (k + 1) → KM.State m,
      pathLaw E (KM.packed n)
          {ω | (fun j => restrictState h (process (times j) ω)) = b} =
        pathLaw E (KM.packed m) {ω | (fun j => process (times j) ω) = b}) :
    (finiteTraceMeasure E n).map (traceRestrict h) = finiteTraceMeasure E m := by
  apply traceMeasure_ext
  intro k times hmono b
  let clipped : Fin (k + 1) → ℝ≥0 := fun j => ⟨max (times j : ℝ) 0, le_max_right _ _⟩
  have hclipped : Monotone clipped := by
    intro i j hij
    exact max_le_max (by exact_mod_cast hmono hij) le_rfl
  have hobs : Measurable (fun v : Trace m => fun j => v (times j)) :=
    Measurable.of_eval fun j => measurable_pi_apply _
  have hB : MeasurableSet {v : Trace m | (fun j => v (times j)) = b} :=
    hobs (measurableSet_singleton b)
  rw [Measure.map_apply (measurable_traceRestrict h) hB]
  have hpre : MeasurableSet ((traceRestrict h : Trace n → Trace m) ⁻¹'
      {v : Trace m | (fun j => v (times j)) = b}) := (measurable_traceRestrict h) hB
  rw [finiteTraceMeasure, finiteTraceMeasure,
    Measure.map_apply (measurable_traceOfSample n) hpre,
    Measure.map_apply (measurable_traceOfSample m) hB]
  have hN : traceOfSample ⁻¹' (traceRestrict h ⁻¹'
      {v : Trace m | (fun j => v (times j)) = b}) =
      {ω : Sample n | (fun j => restrictState h (process (clipped j) ω)) = b} := by
    ext ω
    change ((fun j => restrictState h (DetStructures.Path.timeState (times j) ω)) = b ↔
      (fun j => restrictState h (DetStructures.Path.timeState (max (times j : ℝ) 0) ω)) = b)
    simp only [timeState_max_zero]
  have hM : traceOfSample ⁻¹' {v : Trace m | (fun j => v (times j)) = b} =
      {ω : Sample m | (fun j => process (clipped j) ω) = b} := by
    ext ω
    change ((fun j => DetStructures.Path.timeState (times j) ω) = b ↔
      (fun j => DetStructures.Path.timeState (max (times j : ℝ) 0) ω) = b)
    simp only [timeState_max_zero]
  rw [hN, hM]
  exact hproj clipped hclipped b

/-- Equality of the whole packed rational-time trace laws under any depth
restriction; this is an equality of actual probability measures. -/
theorem finiteTraceMeasure_project (E : Environment) {m n : ℕ} (h : m ≤ n) :
    (finiteTraceMeasure E n).map (traceRestrict h) = finiteTraceMeasure E m := by
  apply traceMeasure_project_of_fdd E h
  intro k times hmono b
  simpa only [restrict_packed] using pathLaw_projected_fdd E h (KM.packed n)
    (packed_admissible n) times hmono b

/-- The exact consistency input for the generic whole-trace depth tower. -/
theorem finiteTraceMeasure_consistent (E : Environment) :
    ProjectiveTrace.Consistent (finiteTraceMeasure E) := by
  intro d
  have he : ProjectiveTrace.traceProject d = traceRestrict (Nat.le_succ d) := by
    funext v q
    exact projectState_eq_restrict (Nat.le_succ d) (v q)
  rw [he]
  exact finiteTraceMeasure_project E (Nat.le_succ d)

/-- Every coordinate rational trace comes from a genuine discrete càdlàg path. -/
theorem traceOfSample_regular {d : ℕ} (ω : Sample d) (l i : Fin d) :
    DiscreteCadlagOscillation.RegularTrace (fun q : ℚ => traceOfSample ω q l i) := by
  exact DiscreteCadlagOscillation.cadlag_ratTrace_regular
    ((process_cadlag ω).continuous_comp (continuous_of_discreteTopology
      (f := fun a : KM.State d => a l i)))

/-- Decoding the rational trace recovers every real-time coordinate of the
actual sample path, rather than merely a version at rational times. -/
theorem rightDecode_traceOfSample {d : ℕ} (ω : Sample d) (l i : Fin d) (t : ℝ) :
    DiscreteCadlag.rightDecode (fun q : ℚ => traceOfSample ω q l i) t = process t ω l i := by
  exact DiscreteCadlag.rightDecode_cadlag_ratTrace
    ((process_cadlag ω).continuous_comp (continuous_of_discreteTopology
      (f := fun a : KM.State d => a l i))) t

theorem finiteTraceMeasure_ae_regular (E : Environment) (d : ℕ) :
    ∀ᵐ v ∂finiteTraceMeasure E d, ∀ l i : Fin d,
      DiscreteCadlagOscillation.RegularTrace (fun q : ℚ => v q l i) := by
  apply ae_map_iff (measurable_traceOfSample d).aemeasurable ?_ |>.2
  · exact Filter.Eventually.of_forall (fun ω l i => traceOfSample_regular ω l i)
  · simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro l
    apply MeasurableSet.iInter
    intro i
    have hm : Measurable (fun v : Trace d => fun q : ℚ => v q l i) :=
      Measurable.of_eval (fun q => (measurable_of_countable
        (fun a : KM.State d => a l i)).comp (measurable_pi_apply q))
    exact hm DiscreteCadlagOscillation.measurableSet_regularTrace

theorem finiteTraceMeasure_ae_admissible (E : Environment) (d : ℕ) :
    ∀ᵐ v ∂finiteTraceMeasure E d, ∀ q : ℚ, KM.Admissible (v q) := by
  apply ae_map_iff (measurable_traceOfSample d).aemeasurable ?_ |>.2
  · filter_upwards [pathLaw_packed_ae_admissible E d] with ω hω
    exact fun q => hω q
  · simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro q
    exact (measurable_pi_apply q : Measurable (fun v : Trace d => v q))
      (Set.to_countable {a : KM.State d | KM.Admissible a} |>.measurableSet)

theorem finiteTraceMeasure_ae_constant_nonpositive (E : Environment) (d : ℕ) :
    ∀ᵐ v ∂finiteTraceMeasure E d, ∀ q : ℚ, q ≤ 0 → v q = v 0 := by
  apply ae_map_iff (measurable_traceOfSample d).aemeasurable ?_ |>.2
  · apply Filter.Eventually.of_forall
    intro ω q hq
    simp only [traceOfSample, process, Rat.cast_zero]
    rw [timeState_nonpositive ω (by exact_mod_cast hq), DetStructures.Path.timeState_zero]
  · simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro q
    by_cases hq : q ≤ 0
    · simp only [hq, iInter_true]
      exact measurableSet_eq_fun
        (measurable_pi_apply q : Measurable (fun v : Trace d => v q))
        (measurable_pi_apply (0 : ℚ) : Measurable (fun v : Trace d => v 0))
    · simp [hq]

theorem finiteTraceMeasure_ae_packed_zero (E : Environment) (d : ℕ) :
    ∀ᵐ v ∂finiteTraceMeasure E d, v 0 = KM.packed d := by
  apply ae_map_iff (measurable_traceOfSample d).aemeasurable ?_ |>.2
  · simpa only [traceOfSample, Rat.cast_zero] using pathLaw_ae_start E (KM.packed d)
  · exact (measurable_pi_apply (0 : ℚ) : Measurable (fun v : Trace d => v 0))
      (measurableSet_singleton (KM.packed d))

#print axioms pathLaw_projected_fdd
#print axioms finiteTraceMeasure_project
#print axioms finiteTraceMeasure_consistent
#print axioms finiteTraceMeasure_ae_regular
#print axioms finiteTraceMeasure_ae_admissible
#print axioms finiteTraceMeasure_ae_constant_nonpositive
#print axioms finiteTraceMeasure_ae_packed_zero
#print axioms rightDecode_traceOfSample

end KM.AlternatingTrace
