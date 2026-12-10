module

public import KM.NaturalDoobSegments
public import KM.RationalSafety
public import KM.UnitSegmentGlue

/-! A countable chain of prescribed unit path probabilities. The adjacent
endpoint determines the actual next segment kernel. Ionescu–Tulcea gives a
measure on sequences of segments, followed by the explicit càdlàg gluing
map. These constructions apply to the horizon-one laws of §2.3. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Filter Set Finset Preorder
open scoped ENNReal NNReal BigOperators
namespace KM.DoobUnitPathChain

variable {α : Type*} [TopologicalSpace (Option α)]

abbrev Segment (α : Type*) [TopologicalSpace (Option α)] := PathSpace.Space (Option α)
abbrev History (α : Type*) [TopologicalSpace (Option α)] (k : ℕ) :=
  Finset.Iic k → Segment α
abbrev Sample (α : Type*) [TopologicalSpace (Option α)] := ℕ → Segment α

def LiveThrough (T : ℝ) (f : Segment α) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ T → PathSpace.eval t f ≠ none

variable [MeasurableSpace (Option α)]

theorem measurableSet_liveThrough [DiscreteTopology (Option α)]
    [MeasurableSingletonClass (Option α)] (T : ℝ) (hT : 0 ≤ T) :
    MeasurableSet {f : Segment α | LiveThrough T f} :=
  RationalSafety.measurableSet_safety (fun y : Option α => y ≠ none)
    (measurableSet_singleton none).compl T hT

theorem measurableSet_liveAll [DiscreteTopology (Option α)]
    [MeasurableSingletonClass (Option α)] :
    MeasurableSet {f : Segment α | ∀ t : ℝ, 0 ≤ t → PathSpace.eval t f ≠ none} := by
  have he : {f : Segment α | ∀ t : ℝ, 0 ≤ t → PathSpace.eval t f ≠ none} =
      ⋂ k : ℕ, {f | LiveThrough (k : ℝ) f} := by
    ext f
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,LiveThrough]
    constructor
    · intro h _ _ ht _
      exact h _ ht
    · intro h t ht
      exact h ⌈t⌉₊ t ht (Nat.le_ceil t)
  rw [he]
  exact MeasurableSet.iInter (fun k => measurableSet_liveThrough _ (Nat.cast_nonneg k))

def terminal {k : ℕ} (p : History α k) : Option α :=
  PathSpace.eval 1 (p ⟨k,Finset.mem_Iic.mpr le_rfl⟩)

theorem terminal_measurable (k : ℕ) : Measurable (@terminal α _ k) :=
  (PathSpace.measurable_eval 1).comp (measurable_pi_apply _)

omit [MeasurableSpace (Option α)] in
@[simp] theorem terminal_frestrictLe (k : ℕ) (f : Sample α) :
    terminal (frestrictLe k f) = PathSpace.eval 1 (f k) := rfl

variable [Countable α] [MeasurableSingletonClass (Option α)]

/-- The auxiliary default is the prescribed initial point. The common live
event below guarantees that terminal values used along the chain are live. -/
def nextKernel (unit : α → Measure (Segment α)) (x : α) (k : ℕ) :
    Kernel (History α k) (Segment α) where
  toFun p := unit ((terminal p).getD x)
  measurable' := (measurable_of_countable
    (fun y : Option α => unit (y.getD x))).comp (terminal_measurable k)

theorem nextKernel_apply (unit : α → Measure (Segment α)) (x : α) (k : ℕ)
    (p : History α k) : nextKernel unit x k p = unit ((terminal p).getD x) := rfl

theorem nextKernel_markov (unit : α → Measure (Segment α))
    (hp : ∀ x, IsProbabilityMeasure (unit x)) (x : α) (k : ℕ) :
    IsMarkovKernel (nextKernel unit x k) :=
  ⟨fun p => hp ((terminal p).getD x)⟩

/-- Actual Ionescu–Tulcea law whose initial segment is sampled from `unit x`. -/
def trajectoryLaw (unit : α → Measure (Segment α))
    (hp : ∀ x, IsProbabilityMeasure (unit x)) (x : α) : Measure (Sample α) :=
  letI : ∀ k, IsMarkovKernel (nextKernel unit x k) := nextKernel_markov unit hp x
  Kernel.trajMeasure (unit x) (nextKernel unit x)

instance trajectoryLaw_probability (unit : α → Measure (Segment α))
    (hp : ∀ x, IsProbabilityMeasure (unit x)) (x : α) :
    IsProbabilityMeasure (trajectoryLaw unit hp x) := by
  let := hp x
  unfold trajectoryLaw
  infer_instance

theorem trajectoryLaw_map_zero (unit : α → Measure (Segment α))
    (hp : ∀ x, IsProbabilityMeasure (unit x)) (x : α) :
    (trajectoryLaw unit hp x).map (fun ω => ω 0) = unit x := by
  let : ∀ k, IsMarkovKernel (nextKernel unit x k) := nextKernel_markov unit hp x
  unfold trajectoryLaw
  exact NaturalDoobSegments.trajMeasure_map_zero _ _

/-- Exact joint law of any complete sampled prefix and the next path segment. -/
theorem trajectory_pair_map (unit : α → Measure (Segment α))
    (hp : ∀ x, IsProbabilityMeasure (unit x)) (x : α) (k : ℕ) :
    (trajectoryLaw unit hp x).map (frestrictLe k) ⊗ₘ nextKernel unit x k =
      (trajectoryLaw unit hp x).map (fun ω => (frestrictLe k ω,ω (k+1))) := by
  let : ∀ j, IsMarkovKernel (nextKernel unit x j) := nextKernel_markov unit hp x
  let := hp x
  unfold trajectoryLaw
  exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure

theorem ae_segment_initial (unit : α → Measure (Segment α))
    (hp : ∀ x, IsProbabilityMeasure (unit x))
    (hi : ∀ y, ∀ᵐ f ∂unit y, PathSpace.eval 0 f = some y) (x : α) :
    ∀ᵐ ω ∂trajectoryLaw unit hp x, PathSpace.eval 0 (ω 0) = some x := by
  have h := hi x
  rw [← trajectoryLaw_map_zero unit hp x] at h
  exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h

section Live
variable [DiscreteTopology (Option α)]
variable (unit : α → Measure (Segment α)) (hp : ∀ x, IsProbabilityMeasure (unit x))
  (hi : ∀ y, ∀ᵐ f ∂unit y, PathSpace.eval 0 f = some y)
  (hl : ∀ y, ∀ᵐ f ∂unit y, LiveThrough 1 f)
include hi hl

theorem ae_successor (x : α) (k : ℕ) :
    ∀ᵐ ω ∂trajectoryLaw unit hp x,
      LiveThrough 1 (ω (k+1)) ∧
        PathSpace.eval 0 (ω (k+1)) = some ((PathSpace.eval 1 (ω k)).getD x) := by
  let q : History α k × Segment α → Prop := fun p =>
    LiveThrough 1 p.2 ∧ PathSpace.eval 0 p.2 = some ((terminal p.1).getD x)
  have hqm : MeasurableSet {p | q p} := by
    apply MeasurableSet.inter ((measurableSet_liveThrough 1 zero_le_one).preimage measurable_snd)
    apply measurableSet_eq_fun ((PathSpace.measurable_eval 0).comp measurable_snd)
    exact (measurable_of_countable (fun y : Option α => some (y.getD x))).comp
      ((terminal_measurable k).comp measurable_fst)
  have hpair : ∀ᵐ p ∂((trajectoryLaw unit hp x).map (frestrictLe k) ⊗ₘ nextKernel unit x k), q p := by
    apply Measure.ae_compProd_of_ae_ae hqm
    apply ae_of_all
    intro p
    change ∀ᵐ f ∂unit ((terminal p).getD x), LiveThrough 1 f ∧ _
    exact (hl _).and (hi _)
  rw [trajectory_pair_map unit hp x k] at hpair
  exact ae_of_ae_map ((measurable_frestrictLe k).prodMk (measurable_pi_apply (k+1))).aemeasurable hpair

/-- Liveness simultaneously on every sampled closed unit interval. -/
theorem ae_segments_live (x : α) :
    ∀ᵐ ω ∂trajectoryLaw unit hp x, ∀ k, LiveThrough 1 (ω k) := by
  apply ae_all_iff.mpr
  intro k
  cases k with
  | zero =>
    have h := hl x
    rw [← trajectoryLaw_map_zero unit hp x] at h
    exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h
  | succ k => exact (ae_successor unit hp hi hl x k).mono (fun _ h => h.1)

theorem ae_endpoint_gluing (x : α) :
    ∀ᵐ ω ∂trajectoryLaw unit hp x, ∀ k,
      PathSpace.eval 0 (ω (k+1)) = PathSpace.eval 1 (ω k) := by
  have hsucc := ae_all_iff.mpr (fun k => ae_successor unit hp hi hl x k)
  filter_upwards [ae_segments_live unit hp hi hl x,hsucc] with ω hv hs k
  have hne := hv k 1 zero_le_one le_rfl
  cases he : PathSpace.eval 1 (ω k) with
  | none => exact False.elim (hne he)
  | some y => simpa only [he,Option.getD_some] using (hs k).2

theorem ae_closed_unit (x : α) :
    ∀ᵐ ω ∂trajectoryLaw unit hp x, ∀ k : ℕ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      UnitSegmentGlue.glue ω ((k : ℝ)+u) = PathSpace.eval u (ω k) := by
  filter_upwards [ae_endpoint_gluing unit hp hi hl x] with ω hw k u hu hu1
  exact UnitSegmentGlue.glue_closed_unit ω hw k u hu hu1

theorem ae_glue_live (x : α) :
    ∀ᵐ ω ∂trajectoryLaw unit hp x,
      ∀ t : ℝ, 0 ≤ t → UnitSegmentGlue.glue ω t ≠ none := by
  filter_upwards [ae_segments_live unit hp hi hl x] with ω hω t ht
  have hlow : 0 ≤ t-(⌊t⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le ht)
  have hhigh : t-(⌊t⌋₊ : ℝ) ≤ 1 := by have := Nat.lt_floor_add_one t; linarith
  simpa only [UnitSegmentGlue.glue,ite_eq_left ht,PathSpace.eval] using hω ⌊t⌋₊ _ hlow hhigh

end Live

/-- Actual law on complete càdlàg paths with the evaluation sigma algebra. -/
def pathLaw (unit : α → Measure (Segment α))
    (hp : ∀ x, IsProbabilityMeasure (unit x)) (x : α) : Measure (Segment α) :=
  (trajectoryLaw unit hp x).map UnitSegmentGlue.pathMap

instance pathLaw_probability (unit : α → Measure (Segment α))
    (hp : ∀ x, IsProbabilityMeasure (unit x)) (x : α) : IsProbabilityMeasure (pathLaw unit hp x) :=
  (Measure.isProbabilityMeasure_map_iff UnitSegmentGlue.pathMap_measurable.aemeasurable).mpr inferInstance

theorem ae_path_initial (unit : α → Measure (Segment α))
    (hp : ∀ x, IsProbabilityMeasure (unit x))
    (hi : ∀ y, ∀ᵐ f ∂unit y, PathSpace.eval 0 f = some y) (x : α) :
    ∀ᵐ f ∂pathLaw unit hp x, PathSpace.eval 0 f = some x := by
  rw [pathLaw,ae_map_iff UnitSegmentGlue.pathMap_measurable.aemeasurable
    (measurableSet_eq_fun (PathSpace.measurable_eval 0) measurable_const)]
  filter_upwards [ae_segment_initial unit hp hi x] with ω hω
  change UnitSegmentGlue.glue ω (0 : ℝ) = some x
  simpa only [Nat.cast_zero,PathSpace.eval,UnitSegmentGlue.glue_natCast] using
    (UnitSegmentGlue.glue_natCast ω 0).trans hω

theorem ae_path_live [DiscreteTopology (Option α)]
    (unit : α → Measure (Segment α)) (hp : ∀ x, IsProbabilityMeasure (unit x))
    (hi : ∀ y, ∀ᵐ f ∂unit y, PathSpace.eval 0 f = some y)
    (hl : ∀ y, ∀ᵐ f ∂unit y, LiveThrough 1 f) (x : α) :
    ∀ᵐ f ∂pathLaw unit hp x, ∀ t : ℝ, 0 ≤ t → PathSpace.eval t f ≠ none := by
  rw [pathLaw,ae_map_iff UnitSegmentGlue.pathMap_measurable.aemeasurable measurableSet_liveAll]
  exact ae_glue_live unit hp hi hl x

/-- Evaluation on a closed nonnegative horizon, with both endpoints kept. -/
def restrictPath (T : ℝ) (f : Segment α) (t : Set.Icc (0 : ℝ) T) : Option α :=
  PathSpace.eval t.val f

omit [Countable α] [MeasurableSingletonClass (Option α)] in
theorem restrictPath_measurable (T : ℝ) : Measurable (restrictPath (α := α) T) :=
  Measurable.of_eval fun t => PathSpace.measurable_eval t.val

theorem first_unit_restriction [DiscreteTopology (Option α)]
    (unit : α → Measure (Segment α)) (hp : ∀ x, IsProbabilityMeasure (unit x))
    (hi : ∀ y, ∀ᵐ f ∂unit y, PathSpace.eval 0 f = some y)
    (hl : ∀ y, ∀ᵐ f ∂unit y, LiveThrough 1 f) (x : α) :
    (pathLaw unit hp x).map (restrictPath 1) = (unit x).map (restrictPath 1) := by
  rw [pathLaw,Measure.map_map (restrictPath_measurable 1) UnitSegmentGlue.pathMap_measurable]
  have he : restrictPath 1 ∘ UnitSegmentGlue.pathMap =ᵐ[trajectoryLaw unit hp x]
      (fun ω : Sample α => restrictPath 1 (ω 0)) := by
    filter_upwards [ae_closed_unit unit hp hi hl x] with ω hω
    funext t
    simpa only [Function.comp_def,restrictPath,PathSpace.eval,UnitSegmentGlue.pathMap,
      Nat.cast_zero,zero_add] using hω 0 t.val t.property.1 t.property.2
  calc
    _ = (trajectoryLaw unit hp x).map (fun ω : Sample α => restrictPath 1 (ω 0)) :=
      Measure.map_congr he
    _ = ((trajectoryLaw unit hp x).map (fun ω : Sample α => ω 0)).map (restrictPath 1) :=
      (Measure.map_map (restrictPath_measurable 1) (measurable_pi_apply 0)).symm
    _ = _ := by rw [trajectoryLaw_map_zero unit hp x]


/-- The actual next whole segment conditioned on any measured prefix event
with specified live terminal point. -/
theorem next_segment_mass (unit : α → Measure (Segment α))
    (hp : ∀ x, IsProbabilityMeasure (unit x)) (x z : α) (k : ℕ)
    (A : Set (History α k)) (hA : MeasurableSet A)
    (hend : ∀ p ∈ A, terminal p = some z)
    (B : Set (Segment α)) (hB : MeasurableSet B) :
    trajectoryLaw unit hp x {ω | frestrictLe k ω ∈ A ∧ ω (k+1) ∈ B} =
      trajectoryLaw unit hp x ((frestrictLe k) ⁻¹' A) * unit z B := by
  let : IsMarkovKernel (nextKernel unit x k) := nextKernel_markov unit hp x k
  have h := congrArg (fun μ : Measure (History α k × Segment α) => μ (A ×ˢ B))
    (trajectory_pair_map unit hp x k)
  rw [Measure.map_apply ((measurable_frestrictLe k).prodMk (measurable_pi_apply (k+1))) (hA.prod hB)] at h
  calc
    _ = ((trajectoryLaw unit hp x).map (frestrictLe k) ⊗ₘ nextKernel unit x k) (A ×ˢ B) := h.symm
    _ = ∫⁻ p in A, nextKernel unit x k p B ∂(trajectoryLaw unit hp x).map (frestrictLe k) :=
      Measure.compProd_apply_prod hA hB
    _ = ∫⁻ _ in A, unit z B ∂(trajectoryLaw unit hp x).map (frestrictLe k) := by
      apply setLIntegral_congr_fun hA
      intro p h
      change nextKernel unit x k p B = unit z B
      rw [nextKernel_apply,hend p h]
      rfl
    _ = _ := by
      rw [lintegral_const]
      simp only [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
      rw [Measure.map_apply (measurable_frestrictLe k) hA,mul_comm]

omit [MeasurableSpace (Option α)] [Countable α] [MeasurableSingletonClass (Option α)] in
/-- A finite prefix of sampled segment tests, including the last segment. -/
def prefixEvent (tests : ℕ → Set (Segment α)) (k : ℕ) : Set (History α k) :=
  {p | ∀ i : Fin (k+1), p ⟨i,Finset.mem_Iic.mpr (by have := i.isLt; omega)⟩ ∈ tests i}

omit [Countable α] [MeasurableSingletonClass (Option α)] in
theorem measurableSet_prefixEvent (tests : ℕ → Set (Segment α))
    (h : ∀ j, MeasurableSet (tests j)) (k : ℕ) : MeasurableSet (prefixEvent tests k) := by
  simp only [prefixEvent,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (h i).preimage (measurable_pi_apply _)

omit [MeasurableSpace (Option α)] [Countable α] [MeasurableSingletonClass (Option α)] in
def samplePrefix (tests : ℕ → Set (Segment α)) (k : ℕ) : Set (Sample α) :=
  frestrictLe k ⁻¹' prefixEvent tests k

omit [MeasurableSpace (Option α)] [Countable α] [MeasurableSingletonClass (Option α)] in
theorem samplePrefix_succ (tests : ℕ → Set (Segment α)) (k : ℕ) :
    samplePrefix tests (k+1) =
      {ω : Sample α | frestrictLe k ω ∈ prefixEvent tests k ∧ ω (k+1) ∈ tests (k+1)} := by
  ext ω
  change (∀ i : Fin ((k+1)+1), _) ↔ (∀ i : Fin (k+1), _) ∧ _
  exact Fin.forall_fin_succ'

/-- A finite prefix of arbitrary measurable segment events whose end states
are specified has the product of the corresponding actual unit masses. -/
theorem samplePrefix_mass (unit : α → Measure (Segment α))
    (hp : ∀ x, IsProbabilityMeasure (unit x)) (x : α)
    (tests : ℕ → Set (Segment α)) (h : ∀ j, MeasurableSet (tests j))
    (ends : ℕ → α) (hend : ∀ j f, f ∈ tests j → PathSpace.eval 1 f = some (ends j)) (k : ℕ) :
    trajectoryLaw unit hp x (samplePrefix tests k) =
      unit x (tests 0) * ∏ j ∈ Finset.range k, unit (ends j) (tests (j+1)) := by
  induction k with
  | zero =>
    have he : samplePrefix tests 0 = (fun ω : Sample α => ω 0) ⁻¹' tests 0 := by
      ext ω
      change (∀ i : Fin 1, _) ↔ _
      exact Fin.forall_fin_one
    rw [he,← Measure.map_apply (measurable_pi_apply 0) (h 0),
      trajectoryLaw_map_zero unit hp x,Finset.range_zero,Finset.prod_empty,mul_one]
  | succ k ih =>
    have ht (p : History α k) (hp' : p ∈ prefixEvent tests k) : terminal p = some (ends k) :=
      hend k _ (hp' ⟨k,Nat.lt_succ_self k⟩)
    rw [samplePrefix_succ tests k,next_segment_mass unit hp x (ends k) k
      (prefixEvent tests k) (measurableSet_prefixEvent tests h k) ht (tests (k+1)) (h (k+1))]
    change trajectoryLaw unit hp x (samplePrefix tests k) * _ = _
    rw [ih,Finset.prod_range_succ,mul_assoc]

#print axioms trajectory_pair_map
#print axioms ae_closed_unit
#print axioms pathLaw_probability
#print axioms ae_path_live
#print axioms ae_path_initial
#print axioms first_unit_restriction
#print axioms next_segment_mass
#print axioms samplePrefix_mass
end KM.DoobUnitPathChain
