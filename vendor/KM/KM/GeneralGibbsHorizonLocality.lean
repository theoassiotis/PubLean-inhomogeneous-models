module

public import KM.GeneralGibbsSurvivalProjection
public import KM.NaturalAlternatingHorizon
public import DetStructures.Path.BirthGeometry

/-! Locality of the actual general array law on a closed box-safe horizon.
Changing rates away from the box or changing the auxiliary clock preserves
the whole restricted law, including every endpoint evaluation. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open MeasureTheory Set
open DetStructures (CountingProbability delta poissonEvolution)
open DetStructures.Path (SurvivalEvent JointEvent timeState pathMeasure trajectoryMeasure)
open KM.AlternatingGeneratorLocality.BoundedHorizon (safeEvalLaw safeEvalLaw_apply evalPath
  evalPath_measurable safeEvalLaw_eq_of_hold_eq map_evalPath_eq_of_evolution_eq)
open KM.NaturalAlternatingHorizon (clamp clamp_end clampPath clampPath_measurable clampPath_clampPath clamp_eq
  extendEval extendEval_measurable measure_eq_of_map_val_eq)
open scoped BigOperators ENNReal NNReal

namespace KM.GeneralGibbs

variable {L : Lattice} {A : Layout} {d : ℕ}

/-- Agreement at each level and integer site in the closed spatial box.
The rates here are the physical rates of that level. -/
def BoxLocalRates (R S : Fin d → Rates) (B : ℕ) : Prop :=
  ∀ l x, x ∈ Icc (-(B : ℤ)) (B : ℤ) →
    (R l).birth x = (S l).birth x ∧ (R l).death x = (S l).death x

theorem local_boxEnvironment (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    {B C : ℕ} (hBC : B ≤ C) :
    BoxLocalRates (boxEnvironment (A := A) R hR B).rates
      (boxEnvironment (A := A) R hR C).rates B := by
  intro l x hx
  have hx' : x ∈ Icc (-(C : ℤ)) (C : ℤ) :=
    ⟨(neg_le_neg (by exact_mod_cast hBC)).trans hx.1, hx.2.trans (by exact_mod_cast hBC)⟩
  simp only [boxEnvironment, BoundedArrayRates.ofSiteBound, truncateRates,
    ite_eq_left hx, ite_eq_left hx', and_self]

private theorem clockGenerator_eq_of_boxLocal (R S : Fin d → Rates)
    (B : ℕ) (h : BoxLocalRates R S B) (a b : LegalState L A d) (ha : boxSafe B a) :
    clockGenerator L A R a.val b.val = clockGenerator L A S a.val b.val := by
  unfold clockGenerator
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  unfold clockRate
  split_ifs
  · cases c.2.2
    · exact (h _ _ (ha _ _)).1
    · exact (h _ _ (ha _ _)).2
  · rfl

private theorem normalizedHold_eq (E F : BoundedArrayRates L A d)
    (B : ℕ) (h : BoxLocalRates E.rates F.rates B) {c : ℝ} (hc : 0 < c)
    (a b : LegalState L A d) (ha : boxSafe B a) :
    UniformizationClock.lazify (E.clock/c) (hold E) a b =
      UniformizationClock.lazify (F.clock/c) (hold F) a b := by
  have hh := clockGenerator_eq_of_boxLocal E.rates F.rates B h a b ha
  rw [generator_eq_hold E a b, generator_eq_hold F a b] at hh
  have he (G : BoundedArrayRates L A d) :
      c * UniformizationClock.lazify (G.clock/c) (hold G) a b =
      G.clock * (hold G a b - delta a b) + c * delta a b := by
    unfold UniformizationClock.lazify
    field_simp [hc.ne']
    ring
  apply mul_left_cancel₀ hc.ne'
  rw [he, he, hh]

/-- Complete evaluation law on the closed interval, restricted to paths
which stay in the box at all real times. -/
def boundedBoxEvalLaw (E : BoundedArrayRates L A d) (B : ℕ) (T : ℝ≥0)
    (a : LegalState L A d) : Measure (Icc (0 : ℝ) (T : ℝ) → LegalState L A d) :=
  safeEvalLaw E.clock (hold E) (hold_probability E) (boxSafe B) T a

theorem boundedBoxEvalLaw_apply (E : BoundedArrayRates L A d) (B : ℕ) (T : ℝ≥0)
    (a : LegalState L A d) {S : Set (Icc (0 : ℝ) (T : ℝ) → LegalState L A d)}
    (hS : MeasurableSet S) :
    boundedBoxEvalLaw E B T a S =
      sampleLaw E a (evalPath T ⁻¹' S ∩ SurvivalEvent (boxSafe B) T) :=
  safeEvalLaw_apply _ _ _ _ _ _ _ hS

theorem boundedBoxEvalLaw_eq (E F : BoundedArrayRates L A d) (B : ℕ)
    (h : BoxLocalRates E.rates F.rates B) (T : ℝ≥0) (a : LegalState L A d) :
    boundedBoxEvalLaw E B T a = boundedBoxEvalLaw F B T a := by
  let c := max E.clock F.clock
  have hc : 0 < c := E.clock_pos.trans_le (le_max_left _ _)
  have common (G : BoundedArrayRates L A d) (hG : G.clock ≤ c) :
      boundedBoxEvalLaw G B T a =
        safeEvalLaw c (UniformizationClock.lazify (G.clock/c) (hold G))
          (UniformizationClock.lazify_countingProbability (hold_probability G)
            (div_nonneg G.clock_pos.le hc.le) ((div_le_one hc).mpr hG))
          (boxSafe B) T a := by
    unfold boundedBoxEvalLaw safeEvalLaw
    congr 1
    apply map_evalPath_eq_of_evolution_eq G.clock_pos hc
    intro t ht
    funext x y
    exact (UniformizationClock.clock_thinning (hold_probability G) G.clock c
      G.clock_pos hG t ht x y).symm
  rw [common E (le_max_left ..), common F (le_max_right ..)]
  exact safeEvalLaw_eq_of_hold_eq hc _ _ _ _ _ (fun x y hx _ =>
    normalizedHold_eq E F B h hc x y hx) T a

/-- The actual sample cropped to the closed horizon and constantly extended
outside it. -/
def clampSample (T : ℝ≥0) (ω : Sample (L := L) (A := A) (d := d)) :
    PathSpace.Space (LegalState L A d) :=
  clampPath T (samplePath ω)

theorem clampSample_measurable (T : ℝ≥0) :
    Measurable (clampSample (L := L) (A := A) (d := d) T) :=
  (clampPath_measurable T).comp measurable_samplePath

/-- The clamped actual path law on the box-survival event. -/
def boundedBoxLaw (E : BoundedArrayRates L A d) (B : ℕ) (T : ℝ≥0)
    (a : LegalState L A d) : Measure (PathSpace.Space (LegalState L A d)) :=
  ((sampleLaw E a).restrict (SurvivalEvent (boxSafe B) T)).map (clampSample T)

theorem boundedBoxLaw_apply (E : BoundedArrayRates L A d) (B : ℕ) (T : ℝ≥0)
    (a : LegalState L A d) {S : Set (PathSpace.Space (LegalState L A d))}
    (hS : MeasurableSet S) :
    boundedBoxLaw E B T a S =
      sampleLaw E a (clampSample T ⁻¹' S ∩ SurvivalEvent (boxSafe B) T) := by
  rw [boundedBoxLaw, Measure.map_apply (clampSample_measurable T) hS,
    Measure.restrict_apply (hS.preimage (clampSample_measurable T))]

theorem boundedBoxLaw_le (E : BoundedArrayRates L A d) {B C : ℕ}
    (hBC : B ≤ C) (T : ℝ≥0) (a : LegalState L A d) :
    boundedBoxLaw E B T a ≤ boundedBoxLaw E C T a := by
  have he : SurvivalEvent (boxSafe (L := L) (A := A) (d := d) B) T ⊆
      SurvivalEvent (boxSafe C) T :=
    fun _ hω t ht hT => boxSafe_mono hBC (hω t ht hT)
  exact Measure.map_mono (Measure.restrict_mono he le_rfl) (clampSample_measurable T)

theorem boundedBoxLaw_map_clampPath_le (E : BoundedArrayRates L A d) (B : ℕ)
    {S T : ℝ≥0} (hST : S ≤ T) (a : LegalState L A d) :
    (boundedBoxLaw E B T a).map (clampPath S) ≤ boundedBoxLaw E B S a := by
  rw [boundedBoxLaw, Measure.map_map (clampPath_measurable S) (clampSample_measurable T)]
  have he : clampPath S ∘ clampSample T = clampSample (L := L) (A := A) (d := d) S := by
    funext ω
    exact clampPath_clampPath hST (samplePath ω)
  rw [he]
  have he : SurvivalEvent (boxSafe (L := L) (A := A) (d := d) B) T ⊆
      SurvivalEvent (boxSafe B) S :=
    fun _ hω t ht hS => hω t ht (hS.trans hST)
  exact Measure.map_mono (Measure.restrict_mono he le_rfl) (clampSample_measurable S)

theorem boundedBoxLaw_univ (E : BoundedArrayRates L A d) (B : ℕ) (T : ℝ≥0)
    (a : LegalState L A d) :
    boundedBoxLaw E B T a univ = sampleLaw E a (SurvivalEvent (boxSafe B) T) := by
  rw [boundedBoxLaw_apply E B T a MeasurableSet.univ, preimage_univ, univ_inter]

instance boundedBoxLaw_finite (E : BoundedArrayRates L A d) (B : ℕ) (T : ℝ≥0)
    (a : LegalState L A d) : IsFiniteMeasure (boundedBoxLaw E B T a) :=
  ⟨by rw [boundedBoxLaw_univ]; exact measure_lt_top _ _⟩

private theorem boundedBoxLaw_map_val (E : BoundedArrayRates L A d) (B : ℕ) (T : ℝ≥0)
    (a : LegalState L A d) :
    (boundedBoxLaw E B T a).map (Subtype.val : PathSpace.Space (LegalState L A d) →
      ℝ → LegalState L A d) = (boundedBoxEvalLaw E B T a).map (extendEval T) := by
  ext S hS
  rw [Measure.map_apply measurable_subtype_coe hS,
    boundedBoxLaw_apply E B T a (hS.preimage measurable_subtype_coe),
    Measure.map_apply (extendEval_measurable T) hS,
    boundedBoxEvalLaw_apply E B T a (hS.preimage (extendEval_measurable T))]
  rfl

/-- The actual safe càdlàg path laws agree even when the original bounded
environments use different auxiliary clocks. -/
theorem boundedBoxLaw_eq (E F : BoundedArrayRates L A d) (B : ℕ)
    (h : BoxLocalRates E.rates F.rates B) (T : ℝ≥0) (a : LegalState L A d) :
    boundedBoxLaw E B T a = boundedBoxLaw F B T a := by
  apply measure_eq_of_map_val_eq
  rw [boundedBoxLaw_map_val, boundedBoxLaw_map_val, boundedBoxEvalLaw_eq E F B h]

/-- Terminal event of the actual bounded safe path law. -/
theorem boundedBoxLaw_endpoint (E : BoundedArrayRates L A d) (B : ℕ)
    (T : ℝ≥0) (a b : LegalState L A d) :
    boundedBoxLaw E B T a {f | PathSpace.eval (T : ℝ) f = b} =
      sampleLaw E a (JointEvent (boxSafe B) T b) := by
  rw [boundedBoxLaw_apply E B T a (measurableSet_eq_fun (PathSpace.measurable_eval T) measurable_const)]
  congr 1
  ext ω
  change (timeState (clamp T T) ω = b ∧ ω ∈ SurvivalEvent (boxSafe B) T) ↔ _
  rw [clamp_end]
  rfl

/-- Terminal observation of a localized path has the exact killed mass
with the original rates. An unsafe endpoint has zero mass. -/
theorem boundedBoxLaw_boxEnvironment_endpoint (R : Fin d → Rates)
    (hR : ∀ l, PhysicalRates L (R l)) {B C : ℕ} (hBC : B ≤ C) (T : ℝ≥0)
    (a b : LegalState L A d) (ha : boxSafe B a) :
    boundedBoxLaw (boxEnvironment (A := A) R hR C) B T a
      {f | PathSpace.eval (T : ℝ) f = b} = finiteKilledMass R B T a b := by
  rw [boundedBoxLaw_endpoint]
  by_cases hb : boxSafe B b
  · exact (finiteKilledMass_eq_jointEvent R hR hBC T T.2 ⟨a,ha⟩ ⟨b,hb⟩).symm
  · have he : JointEvent (boxSafe B) T b = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      exact hb (hω.1 ▸ hω.2 T T.2 le_rfl)
    simp [he, finiteKilledMass, ha, hb]

/-- After the first exit, leave the unsafe array fixed. Until that
exit the auxiliary holding law agrees with the physical holding law. -/
private def absorbingHold (E : BoundedArrayRates L A d) (B : ℕ)
    (a : LegalState L A d) : LegalState L A d → ℝ :=
  if boxSafe B a then hold E a else delta a

private theorem absorbingHold_probability (E : BoundedArrayRates L A d) (B : ℕ)
    (a : LegalState L A d) : CountingProbability (absorbingHold E B a) := by
  by_cases ha : boxSafe B a
  · simpa only [absorbingHold, ite_eq_left ha] using hold_probability E a
  · simpa only [absorbingHold, ite_eq_right ha] using DetStructures.delta_countingProbability a

private def absorbedLaw (E : BoundedArrayRates L A d) (B : ℕ) (a : LegalState L A d) :
    Measure (Sample (L := L) (A := A) (d := d)) :=
  pathMeasure E.clock (absorbingHold E B) (absorbingHold_probability E B) a

private theorem absorbedLaw_ae_safe_end (E : BoundedArrayRates L A d) (B : ℕ)
    (a : LegalState L A d) (t : ℝ) :
    ∀ᵐ ω ∂absorbedLaw E B a, boxSafe B (timeState t ω) →
      ω ∈ SurvivalEvent (boxSafe B) t := by
  let := DetStructures.Path.Clock.clockMeasure_probability E.clock_pos
  have hm : (absorbedLaw E B a).map Prod.snd =
      trajectoryMeasure (absorbingHold E B) (absorbingHold_probability E B) a := by
    simp only [absorbedLaw, pathMeasure, Measure.map_snd_prod, measure_univ, one_smul]
  have hZ : ∀ᵐ Z ∂(absorbedLaw E B a).map Prod.snd,
      ∀ n, absorbingHold E B (Z n) (Z (n+1)) ≠ 0 := by
    rw [hm]
    exact DetStructures.Path.trajectoryMeasure_ae_transitions _ _ _
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hZ] with ω hω
  have hstep (n : ℕ) (hn : ¬ boxSafe B (ω.2 n)) : ω.2 (n+1) = ω.2 n := by
    by_contra he
    exact hω n (by simp [absorbingHold, hn, delta, Ne.symm he])
  have hback {n m : ℕ} (hnm : n ≤ m) (hs : boxSafe B (ω.2 m)) :
      boxSafe B (ω.2 n) := by
    by_contra hn
    have hbad : ¬ boxSafe B (ω.2 m) :=
      Nat.le_induction hn (fun k _ hk => by simpa only [hstep k hk] using hk) m hnm
    exact hbad hs
  intro hend u hu hut
  by_cases hw : DetStructures.Path.Clock.GoodClock ω.1
  · simp only [timeState, ite_eq_left hw] at hend ⊢
    exact hback (DetStructures.Path.Clock.count_mono hw hu hut) hend
  · simpa only [timeState, ite_eq_right hw] using hend

private theorem boxEvalLaw_eq_absorbed (E : BoundedArrayRates L A d) (B : ℕ)
    (T : ℝ≥0) (a : LegalState L A d) :
    boundedBoxEvalLaw E B T a =
      safeEvalLaw E.clock (absorbingHold E B) (absorbingHold_probability E B)
        (boxSafe B) T a :=
  safeEvalLaw_eq_of_hold_eq E.clock_pos (hold E) (absorbingHold E B)
    (hold_probability E) (absorbingHold_probability E B) (boxSafe B)
    (fun x y hx _ => by simp only [absorbingHold, ite_eq_left hx]) T a

private theorem sampleLaw_boxSafe_eq_absorbed (E : BoundedArrayRates L A d)
    (B : ℕ) (T : ℝ≥0) (a : LegalState L A d)
    {S : Set (Icc (0 : ℝ) (T : ℝ) → LegalState L A d)} (hS : MeasurableSet S) :
    sampleLaw E a (evalPath T ⁻¹' S ∩ SurvivalEvent (boxSafe B) T) =
      absorbedLaw E B a (evalPath T ⁻¹' S ∩ SurvivalEvent (boxSafe B) T) := by
  rw [← boundedBoxEvalLaw_apply E B T a hS, boxEvalLaw_eq_absorbed E B T a,
    safeEvalLaw_apply _ _ _ _ _ _ _ hS]
  rfl

private theorem absorbedKernel_eq_finiteKilledMass
    (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    {B C : ℕ} (hBC : B ≤ C) (t : ℝ) (ht : 0 ≤ t) (a b : BoxState L A d B) :
    ENNReal.ofReal (poissonEvolution (boxEnvironment (A := A) R hR C).clock
      (absorbingHold (boxEnvironment (A := A) R hR C) B) t a.val b.val) =
      finiteKilledMass R B t a.val b.val := by
  let E : BoundedArrayRates L A d := boxEnvironment R hR C
  let T : ℝ≥0 := ⟨t,ht⟩
  let times : Fin 1 → ℝ≥0 := fun _ => T
  have hfdd := DetStructures.Path.pathMeasure_fdd E.clock_pos (absorbingHold E B)
    (absorbingHold_probability E B) a.val times (monotone_const) (fun _ => b.val)
  have he :
      {ω : Sample (L := L) (A := A) (d := d) | (fun i => timeState (times i) ω) = fun _ => b.val} =
        {ω | timeState t ω = b.val} := by
    ext ω
    change ((fun _ : Fin 1 => timeState t ω) = fun _ => b.val) ↔ timeState t ω = b.val
    exact ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  rw [he, DetStructures.Path.fdd_delta] at hfdd
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, times, T] at hfdd
  change absorbedLaw E B a.val {ω | timeState t ω = b.val} = _ at hfdd
  have hend :
      absorbedLaw E B a.val {ω | timeState t ω = b.val} =
        absorbedLaw E B a.val (JointEvent (boxSafe B) t b.val) := by
    apply measure_congr
    filter_upwards [absorbedLaw_ae_safe_end E B a.val t] with ω hω
    apply propext
    change timeState t ω = b.val ↔ timeState t ω = b.val ∧ ω ∈ SurvivalEvent (boxSafe B) t
    exact ⟨fun he => ⟨he, hω (he.symm ▸ b.prop)⟩, fun hw => hw.1⟩
  let j : Icc (0 : ℝ) (T : ℝ) := ⟨t, ht, le_rfl⟩
  let S : Set (Icc (0 : ℝ) (T : ℝ) → LegalState L A d) := {f | f j = b.val}
  have hS : MeasurableSet S := measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  have hlocal := sampleLaw_boxSafe_eq_absorbed E B T a.val hS
  change sampleLaw E a.val (JointEvent (boxSafe B) t b.val) =
    absorbedLaw E B a.val (JointEvent (boxSafe B) t b.val) at hlocal
  exact hfdd.symm.trans (hend.trans (hlocal.symm.trans
    (finiteKilledMass_eq_jointEvent R hR hBC t ht a b).symm))

/-- Ordered observations of the actual localized box-safe path, ending
at the horizon, carry the product of the finite killed semigroup.
The list may start after zero or repeat times. -/
theorem boundedBoxLaw_boxEnvironment_fdd
    (R : Fin d → Rates) (hR : ∀ l, PhysicalRates L (R l))
    {B C : ℕ} (hBC : B ≤ C) (a : BoxState L A d B) {m : ℕ}
    (u : Fin (m+1) → ℝ≥0) (hu : Monotone u) (z : Fin (m+1) → BoxState L A d B) :
    boundedBoxLaw (boxEnvironment (A := A) R hR C) B (u (Fin.last m)) a.val
      {f | (fun j => PathSpace.eval (u j : ℝ) f) = fun j => (z j).val} =
      finiteKilledMass R B (u 0) a.val (z 0).val *
        ∏ j : Fin m, finiteKilledMass R B ((u j.succ : ℝ) - u j.castSucc)
          (z j.castSucc).val (z j.succ).val := by
  let E : BoundedArrayRates L A d := boxEnvironment R hR C
  let T := u (Fin.last m)
  let i (j : Fin (m+1)) : Icc (0 : ℝ) (T : ℝ) := ⟨u j, (u j).2, hu (Fin.le_last j)⟩
  let S : Set (Icc (0 : ℝ) (T : ℝ) → LegalState L A d) :=
    {f | (fun j => f (i j)) = fun j => (z j).val}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (measurable_pi_iff.2 fun _ => measurable_pi_apply _) measurable_const
  have hf : MeasurableSet {f : PathSpace.Space (LegalState L A d) |
      (fun j => PathSpace.eval (u j : ℝ) f) = fun j => (z j).val} :=
    measurableSet_eq_fun (measurable_pi_iff.2 fun _ => PathSpace.measurable_eval _) measurable_const
  rw [boundedBoxLaw_apply E B T a.val hf]
  have he : clampSample T ⁻¹'
      {f : PathSpace.Space (LegalState L A d) |
        (fun j => PathSpace.eval (u j : ℝ) f) = fun j => (z j).val} = evalPath T ⁻¹' S := by
    ext ω
    change (fun j => timeState (clamp T (u j)) ω) = (fun j => (z j).val) ↔
      (fun j => timeState (u j) ω) = fun j => (z j).val
    have hclamp (j : Fin (m+1)) : clamp T (u j) = (u j : ℝ) :=
      clamp_eq T (u j).2 (hu (Fin.le_last j))
    simp_rw [hclamp]
  rw [he, sampleLaw_boxSafe_eq_absorbed E B T a.val hS]
  have hs : absorbedLaw E B a.val (evalPath T ⁻¹' S ∩ SurvivalEvent (boxSafe B) T) =
      absorbedLaw E B a.val {ω | (fun j => timeState (u j) ω) = fun j => (z j).val} := by
    apply measure_congr
    filter_upwards [absorbedLaw_ae_safe_end E B a.val T] with ω hω
    apply propext
    change ((fun j => timeState (u j) ω) = fun j => (z j).val) ∧
      ω ∈ SurvivalEvent (boxSafe B) T ↔ ((fun j => timeState (u j) ω) = fun j => (z j).val)
    constructor
    · intro hw
      exact hw.1
    · intro hw
      refine ⟨hw, hω ?_⟩
      have hz := congrFun hw (Fin.last m)
      change timeState T ω = (z (Fin.last m)).val at hz
      exact hz.symm ▸ (z (Fin.last m)).prop
  rw [hs, absorbedLaw, DetStructures.Path.pathMeasure_fdd E.clock_pos _ _ _ u hu,
    DetStructures.Path.fdd_delta, ENNReal.ofReal_mul, ENNReal.ofReal_prod_of_nonneg]
  · rw [absorbedKernel_eq_finiteKilledMass R hR hBC (u 0) (u 0).2 a (z 0)]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    exact absorbedKernel_eq_finiteKilledMass R hR hBC _ (sub_nonneg.mpr (hu j.castSucc_le_succ)) _ _
  · intro j _
    exact (DetStructures.poissonEvolution_countingProbability (absorbingHold_probability E B)
      E.clock _ (mul_nonneg E.clock_pos.le (sub_nonneg.mpr (hu j.castSucc_le_succ))) _).1 _
  · exact (DetStructures.poissonEvolution_countingProbability (absorbingHold_probability E B)
      E.clock _ (mul_nonneg E.clock_pos.le (u 0).2) _).1 _

end KM.GeneralGibbs
