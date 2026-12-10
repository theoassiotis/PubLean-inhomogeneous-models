module

public import KM.NaturalInfiniteAlternatingMarkovKernel

/-! Deterministic-time Markov property of the actual infinite natural
alternating array. Joint laws of the entire past and a future observation
are identified at every finite depth, which determines the infinite law. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
namespace KM.NaturalInfiniteAlternatingMarkov
open NaturalInfiniteAlternating (naturalHalfLine_of_admissible finiteLaw finitePrefix
  finitePrefix_measurable pathLaw pathLaw_map_prefix)

abbrev Past (s : ℝ≥0) := Icc (0 : ℝ) (s : ℝ) → InfiniteState

def closedPast (s : ℝ≥0) (f : InfiniteArraySpace.Space) : Past s :=
  fun u => InfiniteArraySpace.eval u f

theorem closedPast_measurable (s : ℝ≥0) : Measurable (closedPast s) :=
  Measurable.of_eval fun u => InfiniteArraySpace.measurable_eval u

def current (s : ℝ≥0) (v : Past s) : InfiniteState :=
  v ⟨s,s.2,le_rfl⟩

theorem current_measurable (s : ℝ≥0) : Measurable (current s) :=
  measurable_pi_apply _

@[simp] theorem current_closedPast (s : ℝ≥0) (f : InfiniteArraySpace.Space) :
    current s (closedPast s f) = InfiniteArraySpace.eval s f := rfl

def pastPrefix {s : ℝ≥0} (d : ℕ) (v : Past s) : NaturalAlternatingMarkov.Past d s :=
  fun u => restrictArray d (v u)

theorem pastPrefix_measurable (s : ℝ≥0) (d : ℕ) : Measurable (pastPrefix (s := s) d) :=
  InfiniteArrayUniqueness.measurable_observationRestrict d

def jointPrefix {s : ℝ≥0} (d : ℕ) (v : Past s × InfiniteState) :
    NaturalAlternatingMarkov.Past d s × State d :=
  (pastPrefix d v.1, restrictArray d v.2)

theorem jointPrefix_measurable (s : ℝ≥0) (d : ℕ) : Measurable (jointPrefix (s := s) d) :=
  ((pastPrefix_measurable s d).comp measurable_fst).prodMk
    ((InfiniteArrayDecode.measurable_restrictArray d).comp measurable_snd)

private theorem jointMeasure_eq_of_prefix_eq (s : ℝ≥0) {μ ν : Measure (Past s × InfiniteState)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ d, μ.map (jointPrefix d) = ν.map (jointPrefix d)) : μ = ν := by
  let ι := Sum (Icc (0 : ℝ) (s : ℝ)) Unit
  let combine (v : Past s × InfiniteState) (i : ι) :=
    Sum.elim v.1 (fun _ => v.2) i
  let split (v : ι → InfiniteState) : Past s × InfiniteState :=
    (fun u => v (.inl u), v (.inr ()))
  have hcombine : Measurable combine := by
    apply Measurable.of_eval
    rintro (u | u)
    · exact (measurable_pi_apply u).comp measurable_fst
    · exact measurable_snd
  have hsplit : Measurable split :=
    (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hμ : IsProbabilityMeasure (μ.map combine) :=
    (Measure.isProbabilityMeasure_map_iff hcombine.aemeasurable).mpr inferInstance
  have hν : IsProbabilityMeasure (ν.map combine) :=
    (Measure.isProbabilityMeasure_map_iff hcombine.aemeasurable).mpr inferInstance
  have he : μ.map combine = ν.map combine := by
    apply InfiniteArrayUniqueness.observationMeasure_ext
    intro d
    let finiteCombine (v : NaturalAlternatingMarkov.Past d s × State d) (i : ι) :=
      Sum.elim v.1 (fun _ => v.2) i
    have hfinite : Measurable finiteCombine := by
      apply Measurable.of_eval
      rintro (u | u)
      · exact (measurable_pi_apply u).comp measurable_fst
      · exact measurable_snd
    have hc : InfiniteArrayUniqueness.observationRestrict d ∘ combine =
        finiteCombine ∘ jointPrefix d := by
      funext v i
      cases i <;> rfl
    rw [Measure.map_map (InfiniteArrayUniqueness.measurable_observationRestrict d) hcombine,
      Measure.map_map (InfiniteArrayUniqueness.measurable_observationRestrict d) hcombine, hc,
      ← Measure.map_map hfinite (jointPrefix_measurable s d),
      ← Measure.map_map hfinite (jointPrefix_measurable s d), h d]
  have hm := congrArg (fun m : Measure (ι → InfiniteState) => m.map split) he
  change (μ.map combine).map split = (ν.map combine).map split at hm
  rwa [Measure.map_map hsplit hcombine, Measure.map_map hsplit hcombine,
    show split ∘ combine = id from rfl, Measure.map_id, Measure.map_id] at hm

section

variable (R : Rates) (hL : R.lattice = .halfLine) (hA : AdmissibleRates R)

def pastKernel (s t : ℝ≥0) : Kernel (Past s) InfiniteState :=
  (transitionKernel R hL hA t).comap (asLive ∘ current s)
    (asLive_measurable.comp (current_measurable s))

instance pastKernel_markov (s t : ℝ≥0) :
    IsMarkovKernel (pastKernel R hL hA s t) := by
  unfold pastKernel
  infer_instance

theorem pastKernel_map_prefix (s t : ℝ≥0) (v : Past s)
    (hv : InfiniteAdmissible (current s v)) (d : ℕ) :
    ((pastKernel R hL hA s t) v).map (restrictArray d) =
      NaturalAlternatingMarkov.transitionMeasure R hA.1 hL (naturalHalfLine_of_admissible R hL hA)
        t (NaturalAlternatingMarkov.current s (pastPrefix d v)) := by
  change (transitionMeasure R hL hA t (asLive (current s v))).map (restrictArray d) = _
  rw [transitionMeasure_map_prefix, asLive_of_admissible hv]
  rfl

private theorem compProd_map_jointPrefix {s : ℝ≥0} (t : ℝ≥0)
    (μ : Measure (Past s)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, InfiniteAdmissible (current s v)) (d : ℕ) :
    (μ.compProd (pastKernel R hL hA s t)).map (jointPrefix d) =
      (μ.map (pastPrefix d)).compProd
        ((NaturalAlternatingMarkov.transitionKernel R hA.1 hL (naturalHalfLine_of_admissible R hL hA) t)
          |>.comap (NaturalAlternatingMarkov.current s)
            (NaturalAlternatingMarkov.current_measurable s)) := by
  let K := pastKernel R hL hA s t
  let L := (NaturalAlternatingMarkov.transitionKernel R hA.1 hL (naturalHalfLine_of_admissible R hL hA) t)
    |>.comap (NaturalAlternatingMarkov.current (d := d) s) (NaturalAlternatingMarkov.current_measurable s)
  let P := pastPrefix (s := s) d
  have hP : Measurable P := pastPrefix_measurable s d
  have hM : IsProbabilityMeasure ((μ.compProd K).map (jointPrefix d)) :=
    (Measure.isProbabilityMeasure_map_iff (jointPrefix_measurable s d).aemeasurable).mpr inferInstance
  change (μ.compProd K).map (jointPrefix d) = (μ.map P).compProd L
  apply ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod
  · rintro _ ⟨C,hC,B,hB,rfl⟩
    change MeasurableSet C at hC
    change MeasurableSet B at hB
    have he : jointPrefix d ⁻¹' (C ×ˢ B) = (P ⁻¹' C) ×ˢ (restrictArray d ⁻¹' B) := rfl
    have hLB : Measurable (fun v => L v B) := L.measurable_coe hB
    rw [Measure.map_apply (jointPrefix_measurable s d) (hC.prod hB), he,
      Measure.compProd_apply_prod (hC.preimage hP) (hB.preimage (InfiniteArrayDecode.measurable_restrictArray d)),
      Measure.compProd_apply_prod hC hB, Measure.restrict_map hP hC, lintegral_map hLB hP]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hμ] with v hv
    rw [← Measure.map_apply (InfiniteArrayDecode.measurable_restrictArray d) hB]
    change ((pastKernel R hL hA s t) v).map (restrictArray d) B = _
    rw [pastKernel_map_prefix R hL hA s t v hv d]
    rfl
  · rw [Measure.map_apply (jointPrefix_measurable s d) MeasurableSet.univ, preimage_univ,
      Measure.compProd_apply_univ, Measure.compProd_apply_univ,
      Measure.map_apply hP MeasurableSet.univ, preimage_univ]

variable (a : LiveArray)

theorem pathLaw_map_pastPrefix (s : ℝ≥0) (d : ℕ) :
    ((pathLaw R hL hA a.val a.property).map (closedPast s)).map (pastPrefix d) =
      (finiteLaw R hL hA a.val a.property d).map (NaturalAlternatingHorizon.evaluateHorizon s) := by
  rw [Measure.map_map (pastPrefix_measurable s d) (closedPast_measurable s),
    show pastPrefix d ∘ closedPast s = NaturalAlternatingHorizon.evaluateHorizon s ∘ finitePrefix d
      from rfl,
    ← Measure.map_map (NaturalAlternatingHorizon.evaluateHorizon_measurable s) (finitePrefix_measurable d),
    pathLaw_map_prefix]

theorem pastLaw_ae_admissible (s : ℝ≥0) :
    ∀ᵐ v ∂(pathLaw R hL hA a.val a.property).map (closedPast s), InfiniteAdmissible (current s v) := by
  have hm : MeasurableSet {v : Past s | InfiniteAdmissible (current s v)} :=
    InfiniteAlternating.measurableSet_infiniteAdmissible.preimage (current_measurable s)
  rw [ae_map_iff (closedPast_measurable s).aemeasurable hm]
  exact ae_of_all _ fun f => f.property.2.1 s

/-- The entire past of the infinite array and its future observation have
the deterministic-time Markov joint law under the original construction. -/
theorem full_past_joint (s t : ℝ≥0) :
    (pathLaw R hL hA a.val a.property).map
      (fun f => (closedPast s f, InfiniteArraySpace.eval ((s : ℝ)+t) f)) =
      ((pathLaw R hL hA a.val a.property).map (closedPast s)).compProd (pastKernel R hL hA s t) := by
  let μ := pathLaw R hL hA a.val a.property
  let pair (f : InfiniteArraySpace.Space) := (closedPast s f, InfiniteArraySpace.eval ((s : ℝ)+t) f)
  have hpair : Measurable pair :=
    (closedPast_measurable s).prodMk (InfiniteArraySpace.measurable_eval ((s : ℝ)+t))
  have hpast : IsProbabilityMeasure (μ.map (closedPast s)) :=
    (Measure.isProbabilityMeasure_map_iff (closedPast_measurable s).aemeasurable).mpr inferInstance
  have hjoint : IsProbabilityMeasure (μ.map pair) :=
    (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).mpr inferInstance
  change μ.map pair = (μ.map (closedPast s)).compProd (pastKernel R hL hA s t)
  apply jointMeasure_eq_of_prefix_eq s
  intro d
  let finitePair (f : NaturalInfiniteAlternating.FinitePath d) :=
    (NaturalAlternatingHorizon.evaluateHorizon s f, PathSpace.eval ((s : ℝ)+t) f)
  have hf : Measurable finitePair :=
    (NaturalAlternatingHorizon.evaluateHorizon_measurable s).prodMk
      (PathSpace.measurable_eval ((s : ℝ)+t))
  rw [Measure.map_map (jointPrefix_measurable s d) hpair,
    show jointPrefix d ∘ pair = finitePair ∘ finitePrefix d from rfl,
    ← Measure.map_map hf (finitePrefix_measurable d), pathLaw_map_prefix,
    compProd_map_jointPrefix R hL hA t (μ.map (closedPast s)) (pastLaw_ae_admissible R hL hA a s) d,
    pathLaw_map_pastPrefix R hL hA a s d]
  exact NaturalAlternatingMarkov.full_past_joint R hA.1 hL (naturalHalfLine_of_admissible R hL hA)
    ⟨restrictArray d a.val, a.property d⟩ s t

/-- Event formulation of deterministic-time Markov conditioning against
any measurable event of the full infinite-array past. -/
theorem full_past_transition (s t : ℝ≥0)
    (C : Set (Past s)) (hC : MeasurableSet C) (B : Set InfiniteState) (hB : MeasurableSet B) :
    pathLaw R hL hA a.val a.property
      {f | closedPast s f ∈ C ∧ InfiniteArraySpace.eval ((s : ℝ)+t) f ∈ B} =
      ∫⁻ v in C, transitionMeasure R hL hA t (asLive (current s v)) B
        ∂(pathLaw R hL hA a.val a.property).map (closedPast s) := by
  let μ := pathLaw R hL hA a.val a.property
  let pair (f : InfiniteArraySpace.Space) := (closedPast s f, InfiniteArraySpace.eval ((s : ℝ)+t) f)
  have hpair : Measurable pair :=
    (closedPast_measurable s).prodMk (InfiniteArraySpace.measurable_eval ((s : ℝ)+t))
  have hpast : IsProbabilityMeasure (μ.map (closedPast s)) :=
    (Measure.isProbabilityMeasure_map_iff (closedPast_measurable s).aemeasurable).mpr inferInstance
  have he := congrArg (fun η : Measure (Past s × InfiniteState) => η (C ×ˢ B))
    (full_past_joint R hL hA a s t)
  change (μ.map pair) (C ×ˢ B) = ((μ.map (closedPast s)).compProd (pastKernel R hL hA s t)) (C ×ˢ B) at he
  rw [Measure.map_apply hpair (hC.prod hB), Measure.compProd_apply_prod hC hB] at he
  exact he

end

#print axioms full_past_joint
#print axioms full_past_transition

end KM.NaturalInfiniteAlternatingMarkov
