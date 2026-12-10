module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Clopen

/-! Finite inclusion probabilities determine weak convergence on a countable
discrete site space. The limit is an actual law on Boolean configurations. -/
@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.FiniteConfiguration

abbrev Config (ι : Type*) := ι → Bool

variable {ι : Type*} [Countable ι]

/-- All sites in a finite test are occupied. -/
def inclusion (S : Finset ι) : Set (Config ι) := {η | ∀ x ∈ S, η x = true}

/-- A finite test with specified occupied and vacant sites. -/
def pattern (S F : Finset ι) : Set (Config ι) :=
  {η | (∀ x ∈ S, η x = true) ∧ ∀ x ∈ F, η x = false}

omit [Countable ι] in
theorem coordinate_isClopen (x : ι) (b : Bool) : IsClopen {η : Config ι | η x = b} :=
  (isClopen_discrete ({b} : Set Bool)).preimage (continuous_apply x)

omit [Countable ι] in
theorem pattern_isClopen (S F : Finset ι) : IsClopen (pattern S F) := by
  have h : pattern S F = (⋂ x ∈ S, {η : Config ι | η x = true}) ∩
      (⋂ x ∈ F, {η : Config ι | η x = false}) := by
    ext η
    simp only [pattern,mem_inter_iff,mem_ofPred_eq,mem_iInter]
  rw [h]
  exact (isClopen_biInter_finset (fun x _ => coordinate_isClopen x true)).inter
    (isClopen_biInter_finset (fun x _ => coordinate_isClopen x false))

omit [Countable ι] in
theorem pattern_empty (S : Finset ι) : pattern S ∅ = inclusion S := by
  ext η
  simp [pattern,inclusion]

theorem inclusion_isClopen (S : Finset ι) : IsClopen (inclusion S) :=
  pattern_empty S ▸ pattern_isClopen S ∅

/-- One finite inclusion-exclusion step using ordinary real probabilities. -/
theorem pattern_mass_insert [DecidableEq ι] (μ : Measure (Config ι)) [IsFiniteMeasure μ]
    (S F : Finset ι) (x : ι) :
    (μ (pattern S (insert x F))).toReal =
      (μ (pattern S F)).toReal - (μ (pattern (insert x S) F)).toReal := by
  let A := pattern S F
  let T := {η : Config ι | η x = true}
  have hi : A ∩ T = pattern (insert x S) F := by
    ext η
    simp only [A,T,pattern,mem_inter_iff,mem_ofPred_eq,Finset.mem_insert,forall_eq_or_imp]
    tauto
  have hd : A \ T = pattern S (insert x F) := by
    ext η
    simp only [A,T,pattern,Set.mem_sdiff,mem_ofPred_eq,Finset.mem_insert,forall_eq_or_imp]
    cases η x <;> simp
  have h := measureReal_inter_add_sdiff (μ := μ) (s := A) (t := T)
    (coordinate_isClopen x true).isClosed.measurableSet
  rw [hi,hd] at h
  change (μ (pattern (insert x S) F)).toReal + (μ (pattern S (insert x F))).toReal =
    (μ (pattern S F)).toReal at h
  linarith

/-- Inclusion convergence implies existence of every pattern limit. -/
theorem pattern_limit_exists [DecidableEq ι] (μ : ℕ → ProbabilityMeasure (Config ι))
    (hinc : ∀ S : Finset ι, ∃ r : ℝ,
      Tendsto (fun n => ((μ n : Measure (Config ι)) (inclusion S)).toReal) atTop (𝓝 r))
    (S F : Finset ι) : ∃ r : ℝ,
      Tendsto (fun n => ((μ n : Measure (Config ι)) (pattern S F)).toReal) atTop (𝓝 r) := by
  induction F using Finset.induction_on generalizing S with
  | empty => simpa only [pattern_empty] using hinc S
  | @insert x F hx ih =>
    obtain ⟨p,hp⟩ := ih S
    obtain ⟨q,hq⟩ := ih (insert x S)
    exact ⟨p-q,by simpa only [pattern_mass_insert] using hp.sub hq⟩

/-- A compact candidate limit, subsequently identified by its inclusion tests. -/
def limit (μ : ℕ → ProbabilityMeasure (Config ι)) : ProbabilityMeasure (Config ι) :=
  ((Ultrafilter.of (atTop : Filter ℕ)).map μ).lim

private theorem ultra_tendsto (μ : ℕ → ProbabilityMeasure (Config ι)) :
    Tendsto μ (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) (𝓝 (limit μ)) := by
  change Filter.map μ (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) ≤
    𝓝 (((Ultrafilter.of (atTop : Filter ℕ)).map μ).lim)
  rw [← Ultrafilter.coe_map]
  exact Ultrafilter.le_nhds_lim _

/-- Real-valued mass convergence on any clopen set. -/
theorem clopen_real_tendsto {μ : ℕ → ProbabilityMeasure (Config ι)}
    {ν : ProbabilityMeasure (Config ι)} {f : Filter ℕ} (h : Tendsto μ f (𝓝 ν))
    {E : Set (Config ι)} (hE : IsClopen E) :
    Tendsto (fun n => ((μ n : Measure (Config ι)) E).toReal) f
      (𝓝 (((ν : Measure (Config ι)) E).toReal)) := by
  have he := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto h hE
  exact NNReal.continuous_coe.tendsto _ |>.comp he

private def patterns : Set (Set (Config ι)) := {E | ∃ S F : Finset ι, E = pattern S F}

omit [Countable ι] in
private theorem patterns_piSystem [DecidableEq ι] : IsPiSystem (patterns (ι:=ι)) := by
  rintro A ⟨S,F,rfl⟩ B ⟨T,G,rfl⟩ _
  refine ⟨S ∪ T,F ∪ G,?_⟩
  ext η
  simp only [pattern,mem_inter_iff,mem_ofPred_eq,Finset.mem_union,or_imp,forall_and]
  tauto

private theorem patterns_nhds [DecidableEq ι] :
    ∀ (U : Set (Config ι)), IsOpen U → ∀ η ∈ U,
      ∃ E ∈ patterns, E ∈ 𝓝 η ∧ E ⊆ U := by
  intro U hU η hη
  obtain ⟨J,V,hJV,hsub⟩ := isOpen_pi_iff.mp hU η hη
  let S := J.filter (fun x => η x = true)
  let F := J.filter (fun x => η x = false)
  have hpat : η ∈ pattern S F :=
    ⟨fun x hx => (Finset.mem_filter.mp hx).2, fun x hx => (Finset.mem_filter.mp hx).2⟩
  refine ⟨pattern S F,⟨S,F,rfl⟩,(pattern_isClopen S F).isOpen.mem_nhds hpat,?_⟩
  intro ξ hξ
  apply hsub
  intro x hx
  have hh := (hJV x hx).2
  cases he : η x with
  | false =>
    have hxx : ξ x = false := hξ.2 x (Finset.mem_filter.mpr ⟨hx,he⟩)
    simpa only [he,hxx] using hh
  | true =>
    have hxx : ξ x = true := hξ.1 x (Finset.mem_filter.mpr ⟨hx,he⟩)
    simpa only [he,hxx] using hh

/-- Convergence of inclusion probabilities gives weak convergence of the
whole countable discrete point process. -/
theorem tendsto_of_inclusion (μ : ℕ → ProbabilityMeasure (Config ι))
    (hinc : ∀ S : Finset ι, ∃ r : ℝ,
      Tendsto (fun n => ((μ n : Measure (Config ι)) (inclusion S)).toReal) atTop (𝓝 r)) :
    Tendsto μ atTop (𝓝 (limit μ)) := by
  classical
  apply patterns_piSystem.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro E ⟨S,F,rfl⟩
    exact (pattern_isClopen S F).isClosed.measurableSet
  · exact patterns_nhds
  · rintro E ⟨S,F,rfl⟩
    obtain ⟨r,hr⟩ := pattern_limit_exists μ hinc S F
    have hu := clopen_real_tendsto (ultra_tendsto μ) (pattern_isClopen S F)
    have he := tendsto_nhds_unique (hr.mono_left (Ultrafilter.of_le atTop)) hu
    apply NNReal.tendsto_coe.mp
    rw [he] at hr
    exact hr

end InhomogeneousModels.FiniteConfiguration
