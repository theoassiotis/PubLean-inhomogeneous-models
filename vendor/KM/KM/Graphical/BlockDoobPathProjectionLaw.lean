module

public import KM.Graphical.BlockDoobPathProjection

/-! Upper projection identifies the measures of actual càdlàg paths.
The endpoint factorization gives the conditional link of the paths. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology

namespace KM.Graphical.BlockDoobPathHistory

open BlockKernels BlockDoobProjection
open DetStructures (CountingProbability StochasticSemigroup fdd delta)
open AdmissibleDoobHorizon (Eigenfunction)
open AdmissibleKilledProcess (chamberLive liveChamber)
open DoobUnitPathChain (LiveThrough)

section PathLaws

variable {α : Type*} [TopologicalSpace (Option α)] [MeasurableSpace (Option α)]
  [MeasurableSingletonClass (Option α)] [Countable α]

def ConstantBeforeZero (f : Segment α) : Prop := ∀ t : ℝ, t < 0 → PathSpace.eval t f = PathSpace.eval 0 f

theorem measurableSet_constantBeforeZero [DiscreteTopology (Option α)] :
    MeasurableSet {f : Segment α | ConstantBeforeZero f} := by
  have he : {f : Segment α | ConstantBeforeZero f} =
      ⋂ q : ℚ, {f | (q : ℝ) < 0 → PathSpace.eval q f = PathSpace.eval 0 f} := by
    ext f
    simp only [ConstantBeforeZero, mem_ofPred_eq, mem_iInter]
    refine ⟨fun h q hq => h q hq, fun h t ht => ?_⟩
    have hlocal : ∀ᶠ u in 𝓝[>] t, f.val u = f.val t := by
      have hright := f.property.isRightContinuous t
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure] at hright
      exact hright
    obtain ⟨u, htu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hlocal
    obtain ⟨q, htq, hq⟩ := exists_rat_btwn (lt_min htu ht)
    have hvalue := hu ⟨htq, hq.trans_le (min_le_left _ _)⟩
    exact hvalue.symm.trans (h q (hq.trans_le (min_le_right _ _)))
  rw [he]
  apply MeasurableSet.iInter
  intro q
  by_cases hq : (q : ℝ) < 0
  · simp only [hq, true_implies]
    exact measurableSet_eq_fun (PathSpace.measurable_eval q) (PathSpace.measurable_eval 0)
  · simp [hq]

theorem ae_constantBeforeZero [DiscreteTopology (Option α)] (unit : α → Measure (Segment α))
    (hp : ∀ a, IsProbabilityMeasure (unit a)) (a : α) :
    ∀ᵐ f ∂DoobUnitPathChain.pathLaw unit hp a, ConstantBeforeZero f := by
  have h (f : ℕ → Segment α) : ConstantBeforeZero (UnitSegmentGlue.pathMap f) := by
    intro t ht
    change UnitSegmentGlue.glue f t = UnitSegmentGlue.glue f 0
    rw [UnitSegmentGlue.glue_before f t ht]
    simpa only [Nat.cast_zero] using (UnitSegmentGlue.glue_natCast f 0).symm
  rw [DoobUnitPathChain.pathLaw]
  exact (ae_map_iff UnitSegmentGlue.pathMap_measurable.aemeasurable
    measurableSet_constantBeforeZero).2 (ae_of_all _ h)

omit [MeasurableSingletonClass (Option α)] [Countable α] in
private theorem map_subtype_val_injective {μ ν : Measure (Segment α)}
    (he : μ.map Subtype.val = ν.map Subtype.val) : μ = ν := by
  ext A hA
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  simpa only [Measure.map_apply measurable_subtype_coe hB] using
    congrArg (fun m : Measure (ℝ → Option α) => m B) he

/-- The ordered nonnegative live cylinders identify the law on the entire
evaluation-measurable càdlàg space, with the constant negative extension. -/
theorem pathLaw_eq_of_live_cylinders (μ ν : Measure (Segment α))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ f ∂μ, ∀ t : ℝ, 0 ≤ t → PathSpace.eval t f ≠ none)
    (hν : ∀ᵐ f ∂ν, ∀ t : ℝ, 0 ≤ t → PathSpace.eval t f ≠ none)
    (hμ₀ : ∀ᵐ f ∂μ, ConstantBeforeZero f) (hν₀ : ∀ᵐ f ∂ν, ConstantBeforeZero f)
    (hc : ∀ (m : ℕ) (ts : Fin (m+1) → ℝ≥0), Monotone ts →
      ∀ a : Fin (m+1) → α, μ (DoobUnitPathChainFiniteHistory.cylinder ts a) =
        ν (DoobUnitPathChainFiniteHistory.cylinder ts a)) : μ = ν := by
  classical
  apply map_subtype_val_injective
  apply IsProjectiveLimit.unique (P := fun I : Finset ℝ => (ν.map Subtype.val).map I.restrict)
    ?_ (fun _ => rfl)
  intro I
  change (μ.map Subtype.val).map I.restrict = (ν.map Subtype.val).map I.restrict
  simp only [Measure.map_map (Finset.measurable_restrict _) measurable_subtype_coe]
  let times (i : I) : ℝ≥0 := ⟨max i.val 0, le_max_right _ _⟩
  have he (f : Segment α) (hf : ConstantBeforeZero f) : I.restrict f.val =
      fun i : I => PathSpace.eval (times i) f := by
    funext i
    change PathSpace.eval i.val f = PathSpace.eval (max i.val 0) f
    rcases le_or_gt 0 i.val with hi | hi
    · rw [max_eq_left hi]
    · rw [max_eq_right hi.le]
      exact hf i.val hi
  change μ.map (fun f : Segment α => I.restrict f.val) = ν.map (fun f : Segment α => I.restrict f.val)
  rw [Measure.map_congr (hμ₀.mono he), Measure.map_congr (hν₀.mono he)]
  let T := Finset.univ.sup times
  have hbound (i : I) : times i ≤ T := Finset.le_sup (Finset.mem_univ i)
  exact DoobUnitPathChainFiniteHistory.eval_law_eq_of_live_cylinders μ ν T
    (hμ.mono fun _ h t ht _ => h t ht) (hν.mono fun _ h t ht _ => h t ht)
    (fun m ts ht _ => hc m ts ht) times hbound

end PathLaws

section ProjectedPaths

variable {α β : Type*} [TopologicalSpace (Option α)] [MeasurableSpace (Option α)]
  [TopologicalSpace (Option β)] [MeasurableSpace (Option β)]
  [DiscreteTopology (Option α)] [DiscreteTopology (Option β)]
  [MeasurableSingletonClass (Option α)] [MeasurableSingletonClass (Option β)]
  [Countable α] [Countable β]

omit [Countable β] in
theorem ae_projectPath_live (p : α → β) (μ : Measure (Segment α))
    (hlive : ∀ᵐ f ∂μ, ∀ t : ℝ, 0 ≤ t → PathSpace.eval t f ≠ none) :
    ∀ᵐ f ∂μ.map (projectPath p), ∀ t : ℝ, 0 ≤ t → PathSpace.eval t f ≠ none := by
  rw [ae_map_iff (projectPath_measurable p).aemeasurable DoobUnitPathChain.measurableSet_liveAll]
  filter_upwards [hlive] with f hf t ht
  intro hnone
  rw [projectPath_eval] at hnone
  cases hx : PathSpace.eval t f with
  | none => exact hf t ht hx
  | some y => simp only [hx, Option.map_some, Option.some_ne_none] at hnone

theorem ae_projectPath_constantBeforeZero (p : α → β) (μ : Measure (Segment α))
    (h : ∀ᵐ f ∂μ, ConstantBeforeZero f) :
    ∀ᵐ f ∂μ.map (projectPath p), ConstantBeforeZero f := by
  rw [ae_map_iff (projectPath_measurable p).aemeasurable measurableSet_constantBeforeZero]
  filter_upwards [h] with f hf t ht
  exact congrArg (Option.map p) (hf t ht)

end ProjectedPaths

private theorem doobPathLaw_constantBeforeZero (R : Rates) (hA : AdmissibleRates R)
    (dual : Bool) {n : ℕ} {h : Chamber R.lattice n → ℝ} {c : ℝ}
    (he : Eigenfunction R dual h c) (x : Chamber R.lattice n) :
    ∀ᵐ f ∂AdmissibleDoobPathLaw.pathLaw R hA dual he x, ConstantBeforeZero f :=
  ae_constantBeforeZero _ _ _

/-- The projected upper path of Proposition 2.15 is exactly the existing
single-level Doob law on actual càdlàg paths. -/
theorem proposition215_pathLaw (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c)
    (x : Chamber R.lattice (n+1)) :
    (upLinkedPathLaw R hA he x).map (projectPath (chamberLive ∘ UpState.x)) =
      AdmissibleDoobPathLaw.pathLaw R hA false (upLift_eigenfunction R hA he) x := by
  let p := chamberLive ∘ UpState.x (R := R) (n := n)
  let μ := upLinkedPathLaw R hA he x
  have : IsProbabilityMeasure (μ.map (projectPath p)) :=
    (Measure.isProbabilityMeasure_map_iff (projectPath_measurable p).aemeasurable).2 inferInstance
  change μ.map (projectPath p) = _
  apply pathLaw_eq_of_live_cylinders
  · exact ae_projectPath_live p μ (ae_initialMixture _ _ (ae_upPathLaw_live R hA he))
  · exact AdmissibleDoobPathLaw.ae_pathLaw_live R hA false (upLift_eigenfunction R hA he) x
  · exact ae_projectPath_constantBeforeZero p μ
      (ae_initialMixture _ _ (fun _ => ae_constantBeforeZero _ _ _))
  · exact doobPathLaw_constantBeforeZero R hA false (upLift_eigenfunction R hA he) x
  · intro m times ht a
    let z := fun j => AdmissibleKilledProcess.liveChamber (a j)
    have hz : DoobUnitPathChainFiniteHistory.cylinder times a = AdmissibleDoobFDD.cylinder times z := rfl
    rw [hz, upLinkedPathLaw_projected_fdd R hA he x times ht z,
      AdmissibleDoobPathLaw.pathLaw_fdd R hA false (upLift_eigenfunction R hA he) x times ht z]
    simp only [DetStructures.Path.fdd_delta, upTopKernel, BlockDoobProjectionKM.doobKernel_eq_horizon_kernel]

/-- The equal-size upper projection in Theorem 2.16 is the actual dual
single-level Doob law with the finite lift hypothesis of that theorem. -/
theorem theorem216_pathLaw (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c)
    (hf : SameLiftFinite R h) (x : Chamber R.lattice n) :
    (sameLinkedPathLaw R hA he x).map (projectPath (chamberLive ∘ SameState.x)) =
      AdmissibleDoobPathLaw.pathLaw R hA true (sameLift_eigenfunction R hA he hf) x := by
  let p := chamberLive ∘ SameState.x (R := R) (n := n)
  let μ := sameLinkedPathLaw R hA he x
  have : IsProbabilityMeasure μ := sameLinkedPathLaw_probability R hA he hf x
  have : IsProbabilityMeasure (μ.map (projectPath p)) :=
    (Measure.isProbabilityMeasure_map_iff (projectPath_measurable p).aemeasurable).2 inferInstance
  change μ.map (projectPath p) = _
  apply pathLaw_eq_of_live_cylinders
  · exact ae_projectPath_live p μ (ae_initialMixture _ _ (ae_samePathLaw_live R hA he))
  · exact AdmissibleDoobPathLaw.ae_pathLaw_live R hA true (sameLift_eigenfunction R hA he hf) x
  · exact ae_projectPath_constantBeforeZero p μ
      (ae_initialMixture _ _ (fun _ => ae_constantBeforeZero _ _ _))
  · exact doobPathLaw_constantBeforeZero R hA true (sameLift_eigenfunction R hA he hf) x
  · intro m times ht a
    let z := fun j => AdmissibleKilledProcess.liveChamber (a j)
    have hz : DoobUnitPathChainFiniteHistory.cylinder times a = AdmissibleDoobFDD.cylinder times z := rfl
    rw [hz, sameLinkedPathLaw_projected_fdd R hA he hf x times ht z,
      AdmissibleDoobPathLaw.pathLaw_fdd R hA true (sameLift_eigenfunction R hA he hf) x times ht z]
    simp only [DetStructures.Path.fdd_delta, sameTopKernel, BlockDoobProjectionKM.doobKernel_eq_horizon_kernel]

section Endpoint

variable {α : Type*} [TopologicalSpace (Option α)] [MeasurableSpace (Option α)]
  [MeasurableSingletonClass (Option α)]

private theorem initialMixture_endpoint (ν : α → ℝ) (hν : CountingProbability ν)
    (μ : α → Measure (Segment α)) (K : ℝ → α → α → ℝ) (hK : StochasticSemigroup K)
    (hfdd : ∀ a (m : ℕ) (times : Fin (m+1) → ℝ≥0), Monotone times → ∀ z,
      μ a (DoobUnitPathChainFiniteHistory.cylinder times z) =
        ENNReal.ofReal (fdd K (delta a) (fun i => (times i : ℝ)) z))
    (T : ℝ≥0) (b : α) :
    initialMixture ν μ {f | PathSpace.eval T f = some b} =
      ENNReal.ofReal (∑' a, ν a * K T a b) := by
  simpa only [DoobUnitPathChainFiniteHistory.cylinder, forall_const, fdd, Fin.prod_univ_zero, mul_one] using
    initialMixture_fdd ν hν μ K hK hfdd (m := 0) (fun _ => T) monotone_const (fun _ => b)

end Endpoint

/-- The joint atom on the actual path, with its upper-coordinate mass and
conditional link factored. This handles zero-probability upper states
without a division of measures. -/
theorem proposition215_path_endpoint (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c)
    (x : Chamber R.lattice (n+1)) (T : ℝ≥0) (b : UpState R n) :
    upLinkedPathLaw R hA he x {f | PathSpace.eval T f = some b} =
      ENNReal.ofReal (upTopKernel R h c T x b.x) * ENNReal.ofReal (upLink R h b.x b) := by
  rw [upLinkedPathLaw, initialMixture_endpoint _ (upLink_probability R hA.1 h he.1 x)
    _ (upKernelH R h c) (upKernelH_stochasticSemigroup R hA he) (fun a _ => upPathLaw_fdd R hA he a),
    (theorem214_joint R hA he T T.2 x b).tsum_eq]
  exact ENNReal.ofReal_mul ((upTopKernel_stochasticSemigroup R hA he).1 T T.2 x b.x)

theorem theorem216_path_endpoint (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c)
    (hf : SameLiftFinite R h) (x : Chamber R.lattice n) (T : ℝ≥0) (b : SameState R n) :
    sameLinkedPathLaw R hA he x {f | PathSpace.eval T f = some b} =
      ENNReal.ofReal (sameTopKernel R h c T x b.x) * ENNReal.ofReal (sameLink R h b.x b) := by
  rw [sameLinkedPathLaw, initialMixture_endpoint _ (sameLink_probability R hA.1 h he.1 hf x)
    _ (sameKernelH R h c) (sameKernelH_stochasticSemigroup R hA he) (fun a _ => samePathLaw_fdd R hA he a),
    (theorem216_joint R hA he hf T T.2 x b).tsum_eq]
  exact ENNReal.ofReal_mul ((sameTopKernel_stochasticSemigroup R hA he hf).1 T T.2 x b.x)

private theorem path_top_endpoint {α : Type*} [TopologicalSpace (Option α)]
    [DiscreteTopology (Option α)] [MeasurableSpace (Option α)]
    [MeasurableSingletonClass (Option α)] [Countable α]
    (R : Rates) (hA : AdmissibleRates R) (dual : Bool) {n : ℕ}
    {g : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R dual g c)
    (x z : Chamber R.lattice n) (T : ℝ≥0) (p : α → Chamber R.lattice n)
    (μ : Measure (Segment α))
    (hproj : μ.map (projectPath (chamberLive ∘ p)) = AdmissibleDoobPathLaw.pathLaw R hA dual he x) :
    μ {f | (PathSpace.eval T f).map p = some z} =
      ENNReal.ofReal (BlockDoobProjectionAlgebra.kernel (kmDet R dual) g c T x z) := by
  have hD : MeasurableSet {f : AdmissibleDoobHorizon.Sample R n |
      PathSpace.eval T f = some (chamberLive z)} :=
    measurableSet_eq_fun (PathSpace.measurable_eval _) measurable_const
  have hp := congrArg (fun m : Measure (AdmissibleDoobHorizon.Sample R n) =>
    m {f | PathSpace.eval T f = some (chamberLive z)}) hproj
  rw [Measure.map_apply (projectPath_measurable _) hD] at hp
  have hpre : (projectPath (chamberLive ∘ p) ⁻¹' {f | PathSpace.eval T f = some (chamberLive z)}) =
      {f | (PathSpace.eval T f).map p = some z} := by
    ext f
    simp only [mem_preimage, mem_ofPred_eq, projectPath_eval]
    cases h : PathSpace.eval T f with
    | none => simp
    | some a =>
      simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
      exact ⟨fun h => congrArg liveChamber h, congrArg chamberLive⟩
  rw [hpre] at hp
  rw [hp, BlockDoobProjectionKM.doobKernel_eq_horizon_kernel]
  simpa only [AdmissibleDoobFDD.cylinder, forall_const, DetStructures.Path.fdd_delta,
    Fin.prod_univ_zero, mul_one] using
    AdmissibleDoobPathLaw.pathLaw_fdd R hA dual he x (m := 0) (fun _ => T) monotone_const (fun _ => z)

private theorem endpoint_conditional {α X : Type*} [TopologicalSpace (Option α)] [MeasurableSpace (Option α)]
    (p : α → X) (L : X → α → ℝ) (hs : ∀ z b, p b ≠ z → L z b = 0)
    (μ : Measure (Segment α)) (T : ℝ≥0) (z : X) (b : α) (q : X → ℝ≥0∞)
    (hj : μ {f | PathSpace.eval T f = some b} = q (p b) * ENNReal.ofReal (L (p b) b))
    (hx : μ {f | (PathSpace.eval T f).map p = some z} = q z) :
    μ {f | (PathSpace.eval T f).map p = some z ∧ PathSpace.eval T f = some b} =
      μ {f | (PathSpace.eval T f).map p = some z} * ENNReal.ofReal (L z b) := by
  rw [hx]
  by_cases hb : p b = z
  · have hD : {f : Segment α | (PathSpace.eval T f).map p = some z ∧ PathSpace.eval T f = some b} =
        {f | PathSpace.eval T f = some b} := by
      ext f
      simp only [mem_ofPred_eq]
      exact ⟨fun hf => hf.2, fun hf => ⟨by rw [hf, Option.map_some, hb], hf⟩⟩
    rw [hD, hj, hb]
  · have hD : {f : Segment α | (PathSpace.eval T f).map p = some z ∧ PathSpace.eval T f = some b} = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun f hf => hb ?_
      have h := hf.1
      rw [hf.2, Option.map_some] at h
      exact Option.some.inj h
    rw [hD, measure_empty, hs z b hb, ENNReal.ofReal_zero, mul_zero]

/-- Proposition 2.15 on the actual path law. For every upper endpoint,
the normalized link gives the conditional joint endpoint mass. -/
theorem proposition215_path_conditional (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R true h c)
    (x z : Chamber R.lattice (n+1)) (T : ℝ≥0) (b : UpState R n) :
    upLinkedPathLaw R hA he x {f | (PathSpace.eval T f).map UpState.x = some z ∧
        PathSpace.eval T f = some b} =
      upLinkedPathLaw R hA he x {f | (PathSpace.eval T f).map UpState.x = some z} *
        ENNReal.ofReal (upLink R h z b) :=
  endpoint_conditional UpState.x (upLink R h)
    (BlockDoobProjectionAlgebra.normalizedPairLink_support UpState.x UpState.y (linkUp R) h)
    _ T z b (fun y => ENNReal.ofReal (upTopKernel R h c T x y))
    (proposition215_path_endpoint R hA he x T b)
    (path_top_endpoint R hA false (upLift_eigenfunction R hA he) x z T UpState.x _
      (proposition215_pathLaw R hA he x))

/-- The corresponding conditional link on the equal-size actual path law. -/
theorem theorem216_path_conditional (R : Rates) (hA : AdmissibleRates R) {n : ℕ}
    {h : Chamber R.lattice n → ℝ} {c : ℝ} (he : Eigenfunction R false h c)
    (hf : SameLiftFinite R h) (x z : Chamber R.lattice n) (T : ℝ≥0) (b : SameState R n) :
    sameLinkedPathLaw R hA he x {f | (PathSpace.eval T f).map SameState.x = some z ∧
        PathSpace.eval T f = some b} =
      sameLinkedPathLaw R hA he x {f | (PathSpace.eval T f).map SameState.x = some z} *
        ENNReal.ofReal (sameLink R h z b) :=
  endpoint_conditional SameState.x (sameLink R h)
    (BlockDoobProjectionAlgebra.normalizedPairLink_support SameState.x SameState.y (linkSame R) h)
    _ T z b (fun y => ENNReal.ofReal (sameTopKernel R h c T x y))
    (theorem216_path_endpoint R hA he hf x T b)
    (path_top_endpoint R hA true (sameLift_eigenfunction R hA he hf) x z T SameState.x _
      (theorem216_pathLaw R hA he hf x))

#print axioms proposition215_pathLaw
#print axioms theorem216_pathLaw
#print axioms proposition215_path_endpoint
#print axioms theorem216_path_endpoint
#print axioms proposition215_path_conditional
#print axioms theorem216_path_conditional

end KM.Graphical.BlockDoobPathHistory
