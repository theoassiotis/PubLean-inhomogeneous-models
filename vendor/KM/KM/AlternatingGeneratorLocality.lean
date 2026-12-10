module

public import KM.AlternatingBoxComparison
public import KM.RationalSafety
public import KM.UniformizationClock

/-! Locality of actual bounded alternating push–block laws.
At an occupied site j the rates used are λ(j), μ(j), and μ(j+1).
The update geometry, in particular the blocked left move at the wall, is
already encoded by the literal array generator. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators Matrix.Norms.Operator
namespace KM.AlternatingGeneratorLocality
open AlternatingBoxComparison

/-- Rates that can be queried by a depth-d array in box B. Births enter
through B, and the shifted dual birth requires deaths through B+1. -/
def LocalRates (R S : Rates) (B : ℕ) : Prop :=
  (∀ j : ℕ, j ≤ B → R.birth j = S.birth j) ∧
  (∀ j : ℕ, j ≤ B+1 → R.death j = S.death j)

theorem clockRate_eq (R S : Rates) (B : ℕ) (h : LocalRates R S B)
    {d : ℕ} (a : State d) (ha : boxSafe B a) (c : Clock d) :
    clockRate R a c = clockRate S a c := by
  have hb := h.1 (a c.1 c.2.1) (ha c.1 c.2.1)
  have hd := h.2 (a c.1 c.2.1) ((ha c.1 c.2.1).trans (Nat.le_succ _))
  have hds := h.2 (a c.1 c.2.1 + 1) (Nat.succ_le_succ (ha c.1 c.2.1))
  unfold clockRate
  split_ifs with hi
  · cases hp : (Level.ofHeight c.1.val).isDual
    · cases c.2.2
      · simpa only [hp, activeRates, Bool.false_eq_true, ↓reduceIte] using hb
      · simpa only [hp, activeRates, Bool.false_eq_true, ↓reduceIte] using hd
    · cases c.2.2
      · simpa only [hp, activeRates, dualRates, ↓reduceIte, Nat.cast_add, Nat.cast_one] using hds
      · simpa only [hp, activeRates, dualRates, ↓reduceIte] using hb
  · rfl

/-- For safe sources, all actual rates in the generator agree, including
losses from enabled moves whose destinations lie outside the box. -/
theorem arrayGenerator_eq (R S : Rates) (B : ℕ) (h : LocalRates R S B)
    {d : ℕ} (a b : State d) (ha : boxSafe B a) :
    arrayGenerator R d a b = arrayGenerator S d a b := by
  have hclock := clockRate_eq R S B h a ha
  unfold arrayGenerator
  simp only [hclock]

theorem finiteArrayGenerator_eq (R S : Rates) (d B : ℕ) (h : LocalRates R S B) :
    finiteArrayGenerator R d B = finiteArrayGenerator S d B := by
  ext a b
  exact arrayGenerator_eq R S B h (unboxArray a) (unboxArray b)
    (fun l i => Nat.le_of_lt_succ (a l i).isLt)

theorem finitePushBlock_eq (R S : Rates) {d : ℕ} (B : ℕ) (h : LocalRates R S B)
    (t : ℝ) (a b : State d) :
    finitePushBlock R B t a b = finitePushBlock S B t a b := by
  unfold finitePushBlock
  rw [finiteArrayGenerator_eq R S d B h]

/-- The two constructed bounded laws have equal probabilities for the
specified endpoint and survival at every real time in the closed horizon. -/
theorem safe_endpoint_eq (E F : BoundedPaths.Environment) {d : ℕ} (B : ℕ)
    (h : LocalRates E.rates F.rates B) (t : ℝ) (ht : 0 ≤ t) (a b : State d) :
    BoundedAlternating.pathLaw E a (DetStructures.Path.JointEvent (boxSafe B) t b) =
      BoundedAlternating.pathLaw F a (DetStructures.Path.JointEvent (boxSafe B) t b) := by
  rw [← ofReal_finitePushBlock_eq_pathLaw_box, ← ofReal_finitePushBlock_eq_pathLaw_box,
    finitePushBlock_eq E.rates F.rates B h] <;> exact ht


namespace BoundedHorizon

open DetStructures DetStructures.Path Preorder

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Cropping to the entire closed horizon, including observations at the
initial and terminal instants. -/
def evalPath (T : ℝ≥0) (ω : Sample α) : Set.Icc (0 : ℝ) (T : ℝ) → α :=
  fun u => timeState u.val ω

omit [Countable α] [MeasurableSingletonClass α] in
theorem evalPath_measurable (T : ℝ≥0) : Measurable (evalPath (α := α) T) :=
  Measurable.of_eval fun u => measurable_timeState u.val

/-- The Poissonized endpoint kernel determines the evaluation law of the
constructed clock-and-skeleton paths via their checked ordered FDDs. -/
theorem map_evalPath_eq_of_evolution_eq {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (p q : α → α → ℝ) (hp : ∀ a, CountingProbability (p a))
    (hq : ∀ a, CountingProbability (q a))
    (he : ∀ t, 0 ≤ t → poissonEvolution c p t = poissonEvolution C q t)
    (T : ℝ≥0) (x : α) :
    (pathMeasure c p hp x).map (evalPath T) = (pathMeasure C q hq x).map (evalPath T) := by
  let := pathMeasure_probability hc p hp x
  let := pathMeasure_probability hC q hq x
  let μ := (pathMeasure c p hp x).map (evalPath T)
  let ν := (pathMeasure C q hq x).map (evalPath T)
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (evalPath_measurable T).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (evalPath_measurable T).aemeasurable).mpr inferInstance
  have hfinite (I : Finset (Set.Icc (0 : ℝ) (T : ℝ))) : μ.map I.restrict = ν.map I.restrict := by
    dsimp [μ, ν]
    rw [Measure.map_map (Finset.measurable_restrict _) (evalPath_measurable T),
      Measure.map_map (Finset.measurable_restrict _) (evalPath_measurable T)]
    apply Measure.ext_of_singleton
    intro v
    have hm : Measurable (I.restrict ∘ evalPath (α := α) T) :=
      (Finset.measurable_restrict _).comp (evalPath_measurable T)
    rw [Measure.map_apply hm (measurableSet_singleton v),
      Measure.map_apply hm (measurableSet_singleton v)]
    by_cases hI : I.Nonempty
    · obtain ⟨m, hcard⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hI)
      let e : Fin (m+1) ≃o I := I.orderIsoOfFin hcard
      let times : Fin (m+1) → ℝ≥0 := fun j => ⟨(e j).val.val, (e j).val.property.1⟩
      have hmono : Monotone times := fun i j hij => e.monotone hij
      have hset : (I.restrict ∘ evalPath T) ⁻¹' {v} =
          {ω : Sample α | (fun j => timeState (times j) ω) = v ∘ e} := by
        ext ω
        change (fun i : I => timeState i.val.val ω) = v ↔
          (fun j => timeState (times j) ω) = v ∘ e
        constructor
        · intro h
          funext j
          exact congrFun h (e j)
        · intro h
          funext i
          obtain ⟨j, rfl⟩ := e.surjective i
          exact congrFun h j
      rw [hset, pathMeasure_fdd hc p hp x times hmono, pathMeasure_fdd hC q hq x times hmono]
      congr 1
      simp only [fdd_delta, he (times 0) (times 0).2]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      have hj : (times j.castSucc : ℝ) ≤ times j.succ := hmono (Fin.castSucc_le_succ j)
      exact congrFun (congrFun (he _ (sub_nonneg.mpr hj)) ((v ∘ e) j.castSucc)) ((v ∘ e) j.succ)
    · have hz : (I.restrict ∘ evalPath T) ⁻¹' {v} = univ := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_univ, iff_true]
        funext i
        exact False.elim (hI ⟨i.val,i.property⟩)
      rw [hz, measure_univ, measure_univ]
  change μ = ν
  apply ext_of_generate_finite (measurableCylinders (fun _ : Set.Icc (0 : ℝ) (T : ℝ) => α))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro A hA
    obtain ⟨I,B,hB,rfl⟩ := (mem_measurableCylinders A).mp hA
    rw [MeasureTheory.cylinder, ← Measure.map_apply (Finset.measurable_restrict _) hB,
      ← Measure.map_apply (Finset.measurable_restrict _) hB, hfinite]
  · exact measure_univ.trans measure_univ.symm

/-- Measurable survival on the evaluation carrier. Right continuity of the
actual constructed paths allows the countable rational test with the
terminal time added explicitly. -/
def horizonSafe (safe : α → Prop) (T : ℝ≥0) : Set (Set.Icc (0 : ℝ) (T : ℝ) → α) :=
  {f | safe (f ⟨T, T.2, le_rfl⟩) ∧
    ∀ q : {q : ℚ // 0 ≤ q ∧ (q : ℝ) < ↑T},
      safe (f ⟨q.val, by exact_mod_cast q.property.1, q.property.2.le⟩)}

theorem measurableSet_horizonSafe (safe : α → Prop) (T : ℝ≥0) :
    MeasurableSet (horizonSafe safe T) := by
  have hs : MeasurableSet {x : α | safe x} := (Set.to_countable _).measurableSet
  simp only [horizonSafe, Set.ofPred_and, Set.ofPred_forall]
  exact (hs.preimage (measurable_pi_apply _)).inter
    (MeasurableSet.iInter fun q => hs.preimage (measurable_pi_apply _))

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem evalPath_preimage_horizonSafe (safe : α → Prop) (T : ℝ≥0) :
    evalPath T ⁻¹' horizonSafe safe T = SurvivalEvent safe T := by
  let : TopologicalSpace α := ⊥
  let : DiscreteTopology α := ⟨rfl⟩
  ext ω
  rw [mem_preimage]
  change safe (timeState (T : ℝ) ω) ∧
      (∀ q : {q : ℚ // 0 ≤ q ∧ (q : ℝ) < ↑T}, safe (timeState (q.val : ℝ) ω)) ↔
    ∀ u : ℝ, 0 ≤ u → u ≤ T → safe (timeState u ω)
  rw [RationalSafety.safety_iff_rat (fun t => timeState t ω) (timeState_isCadlag ω).isRightContinuous safe T T.2]
  exact and_congr_right (fun _ => ⟨fun h q h0 hT => h ⟨q,h0,hT⟩,
    fun h q => h q.val q.property.1 q.property.2⟩)

/-- Actual path law restricted to the closed-horizon safety event. -/
def safeEvalLaw (c : ℝ) (p : α → α → ℝ) (hp : ∀ a, CountingProbability (p a))
    (safe : α → Prop) (T : ℝ≥0) (x : α) : Measure (Set.Icc (0 : ℝ) (T : ℝ) → α) :=
  ((pathMeasure c p hp x).map (evalPath T)).restrict (horizonSafe safe T)

theorem safeEvalLaw_apply (c : ℝ) (p : α → α → ℝ) (hp : ∀ a, CountingProbability (p a))
    (safe : α → Prop) (T : ℝ≥0) (x : α) (A : Set (Set.Icc (0 : ℝ) (T : ℝ) → α))
    (hA : MeasurableSet A) :
    safeEvalLaw c p hp safe T x A =
      pathMeasure c p hp x (evalPath T ⁻¹' A ∩ SurvivalEvent safe T) := by
  rw [safeEvalLaw, Measure.restrict_apply hA, Measure.map_apply (evalPath_measurable T)
    (hA.inter (measurableSet_horizonSafe safe T)), preimage_inter, evalPath_preimage_horizonSafe]


/-- Safe discrete prefixes have the same entire law when the holding
matrices agree on transitions between safe states. -/
theorem safe_prefixLaw_eq (p q : α → α → ℝ) (hp : ∀ a, CountingProbability (p a))
    (hq : ∀ a, CountingProbability (q a)) (safe : α → Prop)
    (he : ∀ a b, safe a → safe b → p a b = q a b) (x : α) (n : ℕ) :
    ((trajectoryMeasure p hp x).map (frestrictLe n)).restrict {v | ∀ i, safe (v i)} =
      ((trajectoryMeasure q hq x).map (frestrictLe n)).restrict {v | ∀ i, safe (v i)} := by
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.restrict_apply (measurableSet_singleton v),
    Measure.restrict_apply (measurableSet_singleton v)]
  by_cases hv : ∀ i, safe (v i)
  · have hs : ({v} : Set (Finset.Iic n → α)) ∩ {v | ∀ i, safe (v i)} = {v} := by
      ext z
      simp [hv]
    let a : ℕ → α := fun k => if h : k ≤ n then v ⟨k, Finset.mem_Iic.mpr h⟩ else x
    have ha : (frestrictLe n : (ℕ → α) → Finset.Iic n → α) a = v := by
      funext i
      change a i.val = v i
      simp [a, Finset.mem_Iic.mp i.property]
    rw [hs, Measure.map_apply (measurable_frestrictLe _) (measurableSet_singleton v),
      Measure.map_apply (measurable_frestrictLe _) (measurableSet_singleton v), ← ha,
      ← Cylinder, trajectoryMeasure_cylinder, trajectoryMeasure_cylinder]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    have hk₁ : k ≤ n := (Finset.mem_range.mp hk).le
    have hk₂ : k+1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    rw [he _ _ (by simpa only [a, dite_eq_left hk₁] using hv ⟨k, Finset.mem_Iic.mpr hk₁⟩)
      (by simpa only [a, dite_eq_left hk₂] using hv ⟨k+1, Finset.mem_Iic.mpr hk₂⟩)]
  · have hs : ({v} : Set (Finset.Iic n → α)) ∩ {v | ∀ i, safe (v i)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have h : z = v := (Set.mem_singleton_iff.mp hz.1)
      exact hv (h ▸ hz.2)
    rw [hs, measure_empty, measure_empty]

/-- At a fixed common good clock, the complete closed-horizon path
only reads a finite prefix. Prefix-law equality thus gives equality of
the actual safe path measures after integrating over the common clock. -/
theorem safeEvalLaw_eq_of_hold_eq {c : ℝ} (hc : 0 < c)
    (p q : α → α → ℝ) (hp : ∀ a, CountingProbability (p a))
    (hq : ∀ a, CountingProbability (q a)) (safe : α → Prop)
    (he : ∀ a b, safe a → safe b → p a b = q a b)
    (T : ℝ≥0) (x : α) :
    safeEvalLaw c p hp safe T x = safeEvalLaw c q hq safe T x := by
  ext A hA
  rw [safeEvalLaw_apply c p hp safe T x A hA, safeEvalLaw_apply c q hq safe T x A hA]
  have hm : MeasurableSet (evalPath T ⁻¹' A ∩ SurvivalEvent safe T) := by
    rw [← evalPath_preimage_horizonSafe]
    exact ((evalPath_measurable T) hA).inter ((evalPath_measurable T) (measurableSet_horizonSafe safe T))
  rw [pathMeasure, pathMeasure, Measure.prod_apply hm, Measure.prod_apply hm]
  apply lintegral_congr_ae
  filter_upwards [Clock.ae_goodClock hc] with ζ hz
  let k := Clock.count T ζ
  let fromPrefix : (Finset.Iic k → α) → (Set.Icc (0 : ℝ) (T : ℝ) → α) :=
    fun v u => v ⟨Clock.count u.val ζ, Finset.mem_Iic.mpr (Clock.count_mono hz u.property.1 u.property.2)⟩
  have hfrom : Measurable fromPrefix := Measurable.of_eval fun _ => measurable_pi_apply _
  let B := fromPrefix ⁻¹' A
  let S : Set (Finset.Iic k → α) := {v | ∀ i, safe (v i)}
  have hB : MeasurableSet B := hfrom hA
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  have hpre : (Prod.mk ζ) ⁻¹' (evalPath T ⁻¹' A ∩ SurvivalEvent safe T) =
      frestrictLe k ⁻¹' (B ∩ S) := by
    ext Z
    have hn : evalPath T (ζ, Z) = fromPrefix (frestrictLe k Z) := by
      funext u
      simp [evalPath, timeState, hz, fromPrefix, frestrictLe]
    have hs : (ζ,Z) ∈ SurvivalEvent safe T ↔ frestrictLe k Z ∈ S := by
      rw [timeState_survival_iff safe (ζ,Z) hz T T.2]
      constructor
      · intro h i
        exact h i.val (Finset.mem_Iic.mp i.property)
      · intro h i hi
        exact h ⟨i, Finset.mem_Iic.mpr hi⟩
    simp only [mem_preimage, mem_inter_iff, hn, hs]
    rfl
  rw [hpre, ← Measure.map_apply (measurable_frestrictLe _) (hB.inter hS),
    ← Measure.map_apply (measurable_frestrictLe _) (hB.inter hS),
    ← Measure.restrict_apply hB,
    ← Measure.restrict_apply hB,
    safe_prefixLaw_eq p q hp hq safe he x k]

end BoundedHorizon

open BoundedHorizon BoundedAlternating DetStructures DetStructures.Path

/-- Bounded array path probability restricted to staying inside the given
box, on the evaluation carrier of the closed real-time horizon. -/
def safePathLaw (E : BoundedPaths.Environment) {d : ℕ} (B : ℕ) (T : ℝ≥0) (x : State d) :
    Measure (Set.Icc (0 : ℝ) (T : ℝ) → State d) :=
  safeEvalLaw (clock E d) (holding E) (holding_countingProbability E) (boxSafe B) T x

theorem safePathLaw_apply (E : BoundedPaths.Environment) {d : ℕ} (B : ℕ) (T : ℝ≥0) (x : State d)
    (A : Set (Set.Icc (0 : ℝ) (T : ℝ) → State d)) (hA : MeasurableSet A) :
    safePathLaw E B T x A =
      pathLaw E x (evalPath T ⁻¹' A ∩ SurvivalEvent (boxSafe B) T) :=
  safeEvalLaw_apply _ _ _ _ _ _ _ hA

private theorem normalized_holding_eq (E F : BoundedPaths.Environment) {d : ℕ}
    (B : ℕ) (h : LocalRates E.rates F.rates B) {C : ℝ} (hC : 0 < C)
    (a b : State d) (ha : boxSafe B a) :
    UniformizationClock.lazify (clock E d / C) (holding E) a b =
      UniformizationClock.lazify (clock F d / C) (holding F) a b := by
  have hG : clockGenerator E a b = clockGenerator F a b := by
    simp only [clockGenerator, clockRate_eq E.rates F.rates B h a ha]
  rw [clockGenerator_eq_holding, clockGenerator_eq_holding] at hG
  have hl (G : BoundedPaths.Environment) :
      C * UniformizationClock.lazify (clock G d / C) (holding G) a b =
        clock G d * (holding G a b - DetStructures.delta a b) + C * DetStructures.delta a b := by
    unfold UniformizationClock.lazify
    field_simp [hC.ne']
    ring
  apply mul_left_cancel₀ hC.ne'
  rw [hl, hl, hG]

/-- Actual safe laws on the same closed horizon depend only on the original
birth rates through B and death rates through B+1. The auxiliary global
clocks may differ, and no path observations after the horizon are compared. -/
theorem safePathLaw_eq (E F : BoundedPaths.Environment) {d : ℕ} (B : ℕ)
    (h : LocalRates E.rates F.rates B) (T : ℝ≥0) (x : State d) :
    safePathLaw E B T x = safePathLaw F B T x := by
  let C := max (clock E d) (clock F d)
  have hC : 0 < C := (clock_pos E d).trans_le (le_max_left _ _)
  have common (G : BoundedPaths.Environment) (hG : clock G d ≤ C) :
      safePathLaw G B T x =
      safeEvalLaw C (UniformizationClock.lazify (clock G d / C) (holding G))
        (UniformizationClock.lazify_countingProbability (holding_countingProbability G)
          (div_nonneg (clock_pos G d).le hC.le) ((div_le_one hC).mpr hG))
        (boxSafe B) T x := by
    unfold safePathLaw safeEvalLaw
    congr 1
    apply map_evalPath_eq_of_evolution_eq (clock_pos G d) hC
    intro t ht
    funext a b
    exact (UniformizationClock.clock_thinning (holding_countingProbability G) (clock G d) C
      (clock_pos G d) hG t ht a b).symm
  rw [common E (le_max_left ..), common F (le_max_right ..)]
  exact safeEvalLaw_eq_of_hold_eq hC _ _ _ _ _ (fun a b ha _ =>
    normalized_holding_eq E F B h hC a b ha) T x

end KM.AlternatingGeneratorLocality
