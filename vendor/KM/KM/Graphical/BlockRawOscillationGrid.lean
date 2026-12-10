module

public import KM.Graphical.BlockRawTraceRegularity
public import KM.Graphical.BlockRawDomination
public import Mathlib.Data.List.Sort
public import Mathlib.MeasureTheory.Measure.Continuity

/-! Alternating live observations on finite rational grids and passage of
finite-grid survival domination to the complete rational trajectory. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace KM.Graphical.BlockRawOscillationGrid

open DiscreteCadlagOscillation BlockRawTrace
variable {α β : Type*} [Encodable α] [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)]

/-- A finite chronological list witnesses more than `M` live alternating
observations and ends with its lower coordinate in the selected finite set. -/
def Witness (lower : α → β) (B : Finset β) (a b : ℚ) (M : ℕ)
    (f : ℚ → Option α) : Prop :=
  ∃ l : List ℚ, Alternating (encodeTrace f) l ∧
    (∀ q ∈ l, a ≤ q ∧ q ≤ b ∧ f q ≠ none) ∧ M < l.length ∧
      ∃ x, f (l.getLastD b) = some x ∧ lower x ∈ B

/-- The same witness with all its observation times in a given finite grid. -/
def GridWitness (lower : α → β) (B : Finset β) (a b : ℚ) (M : ℕ)
    (I : Finset ℚ) (f : ℚ → Option α) : Prop :=
  ∃ l : List ℚ, Alternating (encodeTrace f) l ∧
    (∀ q ∈ l, q ∈ I ∧ a ≤ q ∧ q ≤ b ∧ f q ≠ none) ∧ M < l.length ∧
      ∃ x, f (l.getLastD b) = some x ∧ lower x ∈ B

theorem gridWitness_mono (lower : α → β) (B : Finset β) (a b : ℚ) (M : ℕ)
    {I J : Finset ℚ} (hIJ : I ⊆ J) :
    {f | GridWitness lower B a b M I f} ⊆ {f | GridWitness lower B a b M J f} := by
  rintro f ⟨l, hl, hmem, hlen, hlast⟩
  exact ⟨l, hl, fun q hq => ⟨hIJ (hmem q hq).1, (hmem q hq).2⟩, hlen, hlast⟩

theorem gridWitness_antitone (lower : α → β) (B : Finset β) (a b : ℚ)
    (I : Finset ℚ) : Antitone (fun M => {f | GridWitness lower B a b M I f}) := by
  intro M N hMN f
  rintro ⟨l, hl, hmem, hlen, hlast⟩
  exact ⟨l, hl, hmem, lt_of_le_of_lt hMN hlen, hlast⟩

theorem witness_antitone (lower : α → β) (B : Finset β) (a b : ℚ) :
    Antitone (fun M => {f | Witness lower B a b M f}) := by
  intro M N hMN f
  rintro ⟨l, hl, hmem, hlen, hlast⟩
  exact ⟨l, hl, hmem, lt_of_le_of_lt hMN hlen, hlast⟩

/-- Every finite witness appears in some finite rational grid. -/
theorem iUnion_gridWitness (lower : α → β) (B : Finset β) (a b : ℚ) (M : ℕ) :
    (⋃ I : Finset ℚ, {f | GridWitness lower B a b M I f}) = {f | Witness lower B a b M f} := by
  ext f
  constructor
  · intro hf
    obtain ⟨I, l, hl, hmem, hlen, hlast⟩ := mem_iUnion.1 hf
    exact ⟨l, hl, fun q hq => (hmem q hq).2, hlen, hlast⟩
  · rintro ⟨l, hl, hmem, hlen, hlast⟩
    exact mem_iUnion.2 ⟨l.toFinset, l, hl,
      fun q hq => ⟨List.mem_toFinset.2 hq, hmem q hq⟩, hlen, hlast⟩

theorem measurableSet_gridWitness (lower : α → β) (B : Finset β) (a b : ℚ)
    (M : ℕ) (I : Finset ℚ) :
    MeasurableSet {f : ℚ → Option α | GridWitness lower B a b M I f} := by
  simp only [GridWitness, ofPred_exists, ofPred_and, ofPred_forall]
  apply MeasurableSet.iUnion
  intro l
  refine ((measurableSet_alternating l).preimage (measurable_encodeTrace (α := Option α))).inter
    (MeasurableSet.inter ?_ ((MeasurableSet.const _).inter ?_))
  · apply MeasurableSet.iInter
    intro q
    apply MeasurableSet.iInter
    intro _
    refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ?_))
    have hq : MeasurableSet {f : ℚ → Option α | f q = none} := by
      change MeasurableSet ((fun f : ℚ → Option α => f q) ⁻¹' ({none} : Set (Option α)))
      exact (measurable_pi_apply q) (measurableSet_singleton _)
    exact hq.compl
  · apply MeasurableSet.iUnion
    intro x
    have hq : MeasurableSet {f : ℚ → Option α | f (l.getLastD b) = some x} := by
      change MeasurableSet ((fun f : ℚ → Option α => f (l.getLastD b)) ⁻¹' ({some x} : Set (Option α)))
      exact (measurable_pi_apply (l.getLastD b)) (measurableSet_singleton _)
    exact hq.inter (MeasurableSet.const _)

theorem measurableSet_witness (lower : α → β) (B : Finset β) (a b : ℚ) (M : ℕ) :
    MeasurableSet {f : ℚ → Option α | Witness lower B a b M f} := by
  rw [← iUnion_gridWitness]
  exact MeasurableSet.iUnion fun I => measurableSet_gridWitness lower B a b M I

/-- Finite-grid domination passes to the full trajectory through continuity
from below along the directed order of all finite rational grids. -/
theorem witness_domination (μ ν : Measure (ℚ → Option α)) (δ : ℝ≥0∞)
    (lower : α → β) (B : Finset β) (a b : ℚ) (M : ℕ)
    (h : ∀ I : Finset ℚ, δ * μ {f | GridWitness lower B a b M I f} ≤
      ν {f | GridWitness lower B a b M I f}) :
    δ * μ {f | Witness lower B a b M f} ≤ ν {f | Witness lower B a b M f} := by
  rw [← iUnion_gridWitness, (show Monotone
    (fun I : Finset ℚ => {f | GridWitness lower B a b M I f}) from
      fun _ _ hIJ => gridWitness_mono lower B a b M hIJ).measure_iUnion,
    (show Monotone (fun I : Finset ℚ => {f | GridWitness lower B a b M I f}) from
      fun _ _ hIJ => gridWitness_mono lower B a b M hIJ).measure_iUnion,
    ENNReal.mul_iSup]
  exact iSup_le fun I => (h I).trans (le_iSup (fun J => ν {f | GridWitness lower B a b M J f}) I)


/-- A common full-witness bound suffices on the right of every finite-grid
estimate, even if the grid used in the stochastic estimate was enlarged. -/
theorem witness_domination_of_full_bound (μ ν : Measure (ℚ → Option α)) (δ : ℝ≥0∞)
    (lower : α → β) (B : Finset β) (a b : ℚ) (M : ℕ)
    (h : ∀ I : Finset ℚ, δ * μ {f | GridWitness lower B a b M I f} ≤
      ν {f | Witness lower B a b M f}) :
    δ * μ {f | Witness lower B a b M f} ≤ ν {f | Witness lower B a b M f} := by
  rw [← iUnion_gridWitness, (show Monotone
    (fun I : Finset ℚ => {f | GridWitness lower B a b M I f}) from
      fun _ _ hIJ => gridWitness_mono lower B a b M hIJ).measure_iUnion,
    ENNReal.mul_iSup]
  rw [iUnion_gridWitness]
  exact iSup_le h

/-- A path with bounded oscillation has no witness beyond its finite bound. -/
theorem not_witness_of_boundedOscillation (lower : α → β) (B : Finset β) (a b : ℚ)
    {f : ℚ → Option α} (hf : BoundedOscillation (encodeTrace f) a b) :
    ∃ N : ℕ, ¬ Witness lower B a b N f := by
  obtain ⟨N, hN⟩ := hf
  refine ⟨N, ?_⟩
  rintro ⟨l, hl, hmem, hlen, _⟩
  exact (not_lt_of_ge (hN l hl (fun q hq => ⟨(hmem q hq).1, (hmem q hq).2.1⟩))) hlen

/-- Survival domination rules out unbounded live oscillations with a fixed
finite set of possible lower hit states. The survivor law may have mass below
one and only needs finite total mass. -/
theorem ae_no_unbounded_witness_of_grid_domination
    (μ ν : Measure (ℚ → Option α)) [IsFiniteMeasure ν] (δ : ℝ≥0∞) (hδ : 0 < δ)
    (lower : α → β) (B : Finset β) (a b : ℚ)
    (hdom : ∀ M (I : Finset ℚ), δ * μ {f | GridWitness lower B a b M I f} ≤
      ν {f | GridWitness lower B a b M I f})
    (hν : ∀ᵐ f ∂ν, BoundedOscillation (encodeTrace f) a b) :
    ∀ᵐ f ∂μ, ∃ N : ℕ, ¬ Witness lower B a b N f := by
  let W (M : ℕ) : Set (ℚ → Option α) := {f | Witness lower B a b M f}
  have hnull : ν (⋂ M, W M) = 0 := by
    apply measure_mono_null (t := {f | ¬ BoundedOscillation (encodeTrace f) a b})
    · intro f hf hfin
      obtain ⟨N, hN⟩ := not_witness_of_boundedOscillation lower B a b hfin
      exact hN (mem_iInter.1 hf N)
    · exact ae_iff.mp hν
  have hlim : Tendsto (fun M => ν (W M)) atTop (𝓝 0) := by
    rw [← hnull]
    exact tendsto_measure_iInter_atTop (fun M => (measurableSet_witness lower B a b M).nullMeasurableSet)
      (witness_antitone lower B a b) ⟨0, measure_ne_top ν _⟩
  have hle (M : ℕ) : δ * μ (⋂ N, W N) ≤ ν (W M) := by
    exact (mul_le_mul_right (measure_mono (iInter_subset W M)) δ).trans
      (witness_domination μ ν δ lower B a b M (hdom M))
  have hz : δ * μ (⋂ N, W N) = 0 :=
    le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hle)
  have hm : μ (⋂ N, W N) = 0 := (mul_eq_zero.mp hz).resolve_left hδ.ne'
  apply ae_iff.mpr
  have he : {f : ℚ → Option α | ¬ ∃ N, ¬ Witness lower B a b N f} = ⋂ N, W N := by
    ext f
    simp [W]
  rw [he]
  exact hm


/-- Survival domination rules out unbounded live oscillations with a fixed
finite set of possible lower hit states. The survivor law may have mass below
one and only needs finite total mass. -/
theorem ae_no_unbounded_witness_of_full_domination
    (μ ν : Measure (ℚ → Option α)) [IsFiniteMeasure ν] (δ : ℝ≥0∞) (hδ : 0 < δ)
    (lower : α → β) (B : Finset β) (a b : ℚ)
    (hdom : ∀ M (I : Finset ℚ), δ * μ {f | GridWitness lower B a b M I f} ≤
      ν {f | Witness lower B a b M f})
    (hν : ∀ᵐ f ∂ν, BoundedOscillation (encodeTrace f) a b) :
    ∀ᵐ f ∂μ, ∃ N : ℕ, ¬ Witness lower B a b N f := by
  let W (M : ℕ) : Set (ℚ → Option α) := {f | Witness lower B a b M f}
  have hnull : ν (⋂ M, W M) = 0 := by
    apply measure_mono_null (t := {f | ¬ BoundedOscillation (encodeTrace f) a b})
    · intro f hf hfin
      obtain ⟨N, hN⟩ := not_witness_of_boundedOscillation lower B a b hfin
      exact hN (mem_iInter.1 hf N)
    · exact ae_iff.mp hν
  have hlim : Tendsto (fun M => ν (W M)) atTop (𝓝 0) := by
    rw [← hnull]
    exact tendsto_measure_iInter_atTop (fun M => (measurableSet_witness lower B a b M).nullMeasurableSet)
      (witness_antitone lower B a b) ⟨0, measure_ne_top ν _⟩
  have hle (M : ℕ) : δ * μ (⋂ N, W N) ≤ ν (W M) := by
    exact (mul_le_mul_right (measure_mono (iInter_subset W M)) δ).trans
      (witness_domination_of_full_bound μ ν δ lower B a b M (hdom M))
  have hz : δ * μ (⋂ N, W N) = 0 :=
    le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hle)
  have hm : μ (⋂ N, W N) = 0 := (mul_eq_zero.mp hz).resolve_left hδ.ne'
  apply ae_iff.mpr
  have he : {f : ℚ → Option α | ¬ ∃ N, ¬ Witness lower B a b N f} = ⋂ N, W N := by
    ext f
    simp [W]
  rw [he]
  exact hm


/-- A stopping test whose current state is the final selected observation. -/
def endingHit {γ : Type*} (good : γ → Prop) (M : ℕ) (hist : List γ) (z : γ) : Prop :=
  good z ∧ ∃ L : List γ, L.Sublist hist.reverse ∧
    List.IsChain (· ≠ ·) (L ++ [z]) ∧ M < (L ++ [z]).length

/-- A scan hits exactly at some prefix of the supplied chronology. -/
theorem hitsOn_iff_exists_prefix {γ : Type*} (hit : List γ → γ → Prop)
    (hist : List γ) (x : γ) (ys : List γ) :
    BlockRawDomination.hitsOn hit hist x ys ↔
      ∃ pre z post, x :: ys = pre ++ z :: post ∧ hit (pre.reverse ++ hist) z := by
  induction ys generalizing hist x with
  | nil =>
    simp only [BlockRawDomination.hitsOn]
    constructor
    · intro h
      exact ⟨[], x, [], rfl, h⟩
    · rintro ⟨pre, z, post, he, h⟩
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at he
        simpa only [he.1, List.reverse_nil, List.nil_append] using h
      | cons p pre =>
        have hh := congrArg List.length he
        simp only [List.length_cons, List.length_append, List.length_nil] at hh
        omega
  | cons y ys ih =>
    simp only [BlockRawDomination.hitsOn]
    constructor
    · rintro (h | h)
      · exact ⟨[], x, y::ys, rfl, h⟩
      · obtain ⟨pre, z, post, he, hh⟩ := (ih (x::hist) y).1 h
        refine ⟨x::pre, z, post, by simp [he], ?_⟩
        simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hh
    · rintro ⟨pre, z, post, he, hh⟩
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at he
        exact Or.inl (by simpa only [he.1, List.reverse_nil, List.nil_append] using hh)
      | cons p pre =>
        have hp : x = p := (List.cons.inj he).1
        have hetail : y::ys = pre ++ z::post := (List.cons.inj he).2
        subst p
        apply Or.inr
        apply (ih (x::hist) y).2
        refine ⟨pre, z, post, hetail, ?_⟩
        simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hh

private theorem sublist_ending_split {γ : Type*} {L full : List γ} {z : γ}
    (h : (L ++ [z]).Sublist full) :
    ∃ pre post, full = pre ++ z :: post ∧ L.Sublist pre := by
  obtain ⟨pre, tail, he, hL, hz⟩ := List.append_sublist_iff.1 h
  have hmem : z ∈ tail := List.singleton_sublist.1 hz
  obtain ⟨left, right, rfl⟩ := List.mem_iff_append.1 hmem
  refine ⟨pre ++ left, right, ?_, ?_⟩
  · simpa only [List.append_assoc] using he
  · exact hL.trans (List.sublist_append_left pre left)

/-- Any selected alternating sublist ending in a good state triggers the
finite-history stopping test at a prefix of the grid. -/
theorem hitsOn_of_ending_sublist {γ : Type*} (good : γ → Prop) (M : ℕ)
    (x z : γ) (ys L : List γ) (hsub : (L ++ [z]).Sublist (x::ys))
    (hchain : List.IsChain (· ≠ ·) (L ++ [z])) (hlen : M < (L ++ [z]).length)
    (hgood : good z) :
    BlockRawDomination.hitsOn (endingHit good M) [] x ys := by
  obtain ⟨pre, post, he, hL⟩ := sublist_ending_split hsub
  apply (hitsOn_iff_exists_prefix _ [] x ys).2
  refine ⟨pre, z, post, he, hgood, L, ?_, hchain, hlen⟩
  simpa only [List.append_nil, List.reverse_reverse] using hL

/-- Every stopping hit supplies an alternating sublist of the full ordered
observations, ending at a good state. -/
theorem ending_sublist_of_hitsOn {γ : Type*} (good : γ → Prop) (M : ℕ)
    (x : γ) (ys : List γ)
    (h : BlockRawDomination.hitsOn (endingHit good M) [] x ys) :
    ∃ L z, (L ++ [z]).Sublist (x::ys) ∧ List.IsChain (· ≠ ·) (L ++ [z]) ∧
      M < (L ++ [z]).length ∧ good z := by
  obtain ⟨pre, z, post, he, hg, L, hL, hc, hn⟩ := (hitsOn_iff_exists_prefix _ [] x ys).1 h
  have hL' : L.Sublist pre := by simpa only [List.append_nil, List.reverse_reverse] using hL
  refine ⟨L, z, ?_, hc, hn, hg⟩
  rw [he]
  exact (hL'.append (List.Sublist.refl [z])).trans (by
    simpa only [List.append_assoc, List.singleton_append] using List.sublist_append_left (pre ++ [z]) post)



private theorem alternating_map_iff {γ : Type*} (f : ℚ → γ) [Encodable γ] (l : List ℚ) :
    Alternating (encodeTrace f) l ↔
      List.IsChain (fun q r : ℚ => q < r) l ∧ List.IsChain (· ≠ ·) (l.map f) := by
  rw [Alternating, List.isChain_map]
  induction l with
  | nil => simp
  | cons p l ih =>
    cases l with
    | nil => simp
    | cons q l =>
      simp only [List.isChain_cons_cons, encodeTrace] at *
      rw [Encodable.encode_injective.ne_iff]
      tauto

/-- Mapping a chronological witness into any containing sorted grid gives a
hit of the finite-history stopping predicate. -/
theorem hitsOn_of_gridWitness (lower : α → β) (B : Finset β) (a b : ℚ)
    (M : ℕ) (I : Finset ℚ) (f : ℚ → Option α) (x : Option α)
    (hW : GridWitness lower B a b M I f) :
    BlockRawDomination.hitsOn
      (endingHit (fun z : Option α => ∃ y, z = some y ∧ lower y ∈ B) M)
      [] x ((I.sort (· ≤ ·)).map f) := by
  obtain ⟨l, hl, hmem, hlen, hlast⟩ := hW
  have htime := (alternating_map_iff f l).1 hl
  have hp : l.Pairwise (· ≤ ·) :=
    (List.isChain_iff_pairwise.mp htime.1).imp (fun h => h.le)
  have hn : l.Nodup := (List.isChain_iff_pairwise.mp htime.1).nodup
  have hsub : l.Sublist (I.sort (· ≤ ·)) := by
    apply List.sublist_of_subperm_of_pairwise (List.subperm_of_subset hn ?_) hp (I.pairwise_sort _)
    intro q hq
    exact (Finset.mem_sort _).2 (hmem q hq).1
  have hne : l ≠ [] := by intro he; simp [he] at hlen
  have hend : l = l.dropLast ++ [l.getLastD b] := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast hne, Option.getD_some]
    exact (List.dropLast_append_getLast hne).symm
  have hmapeq : l.map f = l.dropLast.map f ++ [f (l.getLastD b)] := by
    simpa only [List.map_append, List.map_singleton] using congrArg (List.map f) hend
  have hmapped : (l.dropLast.map f ++ [f (l.getLastD b)]).Sublist (x :: (I.sort (· ≤ ·)).map f) := by
    rw [← hmapeq]
    exact (hsub.map f).cons x
  apply hitsOn_of_ending_sublist _ M x (f (l.getLastD b)) _ (l.dropLast.map f) hmapped
  · rw [← hmapeq]
    exact htime.2
  · rw [← hmapeq, List.length_map]
    exact hlen
  · exact hlast

private theorem chain_lt_of_le_ne {γ : Type*} (f : ℚ → γ) (l : List ℚ)
    (hle : List.IsChain (fun q r => q ≤ r) l)
    (hne : List.IsChain (fun q r => f q ≠ f r) l) : List.IsChain (fun q r => q < r) l := by
  induction l with
  | nil => simp
  | cons q l ih =>
    cases l with
    | nil => simp
    | cons r l =>
      have hle' := List.isChain_cons_cons.1 hle
      have hne' := List.isChain_cons_cons.1 hne
      exact List.isChain_cons_cons.2 ⟨lt_of_le_of_ne hle'.1 (fun h => hne'.1 (congrArg f h)),
        ih hle'.2 hne'.2⟩

/-- A hit along a nondecreasing time grid gives a live chronological witness
when every grid value is live. Repeated times create equal adjacent values,
so the selected alternating sublist has strictly increasing times. -/
theorem witness_of_hitsOn_sorted (lower : α → β) (B : Finset β) (a b : ℚ) (M : ℕ)
    (f : ℚ → Option α) (qs : List ℚ)
    (hs : (a::qs).Pairwise (· ≤ ·))
    (hb : ∀ q ∈ a::qs, a ≤ q ∧ q ≤ b)
    (hlive : ∀ q ∈ a::qs, f q ≠ none)
    (hhit : BlockRawDomination.hitsOn
      (endingHit (fun z : Option α => ∃ y, z = some y ∧ lower y ∈ B) M)
      [] (f a) (qs.map f)) : Witness lower B a b M f := by
  obtain ⟨L, z, hsub, hc, hn, hz⟩ := ending_sublist_of_hitsOn _ M (f a) (qs.map f) hhit
  have hmap : (L ++ [z]).Sublist ((a::qs).map f) := by simpa only [List.map_cons] using hsub
  obtain ⟨l, hl, he⟩ := List.sublist_map_iff.1 hmap
  have hp : l.Pairwise (· ≤ ·) := hs.sublist hl
  have htime : List.IsChain (fun q r => q < r) l := by
    apply chain_lt_of_le_ne f l (List.isChain_iff_pairwise.mpr hp)
    rw [← List.isChain_map, ← he]
    exact hc
  have hlast : f (l.getLastD b) = z := by
    have heLast := congrArg (fun values : List (Option α) => values.getLastD (f b)) he
    simpa only [List.getLastD_concat, List.getLastD_map] using heLast.symm
  refine ⟨l, (alternating_map_iff f l).2 ⟨htime, ?_⟩, ?_, ?_, ?_⟩
  · rw [← he]
    exact hc
  · intro q hq
    exact ⟨(hb q (hl.subset hq)).1, (hb q (hl.subset hq)).2, hlive q (hl.subset hq)⟩
  · have hh := congrArg List.length he
    rw [List.length_map] at hh
    omega
  · obtain ⟨y, hy, hB⟩ := hz
    exact ⟨y, hlast.trans hy, hB⟩

private theorem alternating_dropLast_live {f : ℚ → Option α}
    (habs : ∀ q r : ℚ, q ≤ r → f q = none → f r = none)
    (l : List ℚ) (hl : Alternating (encodeTrace f) l) :
    ∀ q ∈ l.dropLast, f q ≠ none := by
  induction l with
  | nil => simp
  | cons p l ih =>
    cases l with
    | nil => simp
    | cons r l =>
      have hh := List.isChain_cons_cons.1 hl
      rw [List.dropLast_cons_cons]
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · intro hp
        have hr := habs q r hh.1.1.le hp
        exact hh.1.2 (by simp only [encodeTrace, hp, hr])
      · exact ih hh.2 q hq

/-- Absorption permits only a final cemetery observation in an alternating
list. A bound for live witnesses therefore bounds every oscillation list. -/
theorem boundedOscillation_of_noWitness (lower : α → β) (B : Finset β) (a b : ℚ)
    {f : ℚ → Option α}
    (habs : ∀ q r : ℚ, q ≤ r → f q = none → f r = none)
    (hB : ∀ q : ℚ, a ≤ q → q ≤ b → ∀ x, f q = some x → lower x ∈ B)
    (hW : ∃ N : ℕ, ¬ Witness lower B a b N f) :
    BoundedOscillation (encodeTrace f) a b := by
  obtain ⟨N, hN⟩ := hW
  refine ⟨N+1, fun l hl hb => ?_⟩
  by_contra hn
  have hlen : N < l.dropLast.length := by simp only [List.length_dropLast]; omega
  have hne : l.dropLast ≠ [] := by
    intro he
    rw [he] at hlen
    simp at hlen
  have hlast : l.dropLast.getLastD b ∈ l.dropLast := by
    cases hd : l.dropLast with
    | nil => exact (hne hd).elim
    | cons p ps =>
      rw [List.getLastD_cons]
      exact List.getLastD_mem_cons
  have hlastl : l.dropLast.getLastD b ∈ l := List.dropLast_subset l hlast
  have hLive := alternating_dropLast_live habs l hl
  have hf : f (l.dropLast.getLastD b) ≠ none := hLive _ hlast
  cases hx : f (l.dropLast.getLastD b) with
  | none => exact hf hx
  | some x =>
    apply hN
    refine ⟨l.dropLast, hl.dropLast, ?_, hlen, x, hx, ?_⟩
    · intro q hq
      have h := hb q (List.dropLast_subset l hq)
      exact ⟨h.1, h.2, hLive q hq⟩
    · exact hB _ (hb _ hlastl).1 (hb _ hlastl).2 x hx


private theorem alternating_tail_pos {f : ℚ → Option α}
    (hzero : ∀ q : ℚ, q ≤ 0 → f q = f 0)
    (l : List ℚ) (hl : Alternating (encodeTrace f) l) :
    ∀ q ∈ l.tail, 0 < q := by
  cases l with
  | nil => simp
  | cons p l =>
    cases l with
    | nil => simp
    | cons r l =>
      have hh := List.isChain_cons_cons.1 hl
      have hr : 0 < r := by
        by_contra hn
        have hr0 : r ≤ 0 := le_of_not_gt hn
        have hp0 : p ≤ 0 := hh.1.1.le.trans hr0
        exact hh.1.2 (by simp only [encodeTrace, hzero p hp0, hzero r hr0])
      have horder : List.IsChain (fun q r : ℚ => q < r) (r::l) :=
        hh.2.imp (fun _ _ h => h.1)
      have hpw := List.isChain_iff_pairwise.1 horder
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hr
      · exact hr.trans ((List.pairwise_cons.1 hpw).1 q hq)

/-- Bounds on nonnegative horizons extend to the entire rational trace
when all nonpositive observations equal the initial value. -/
theorem finiteOscillation_of_nonnegative_bounds {f : ℚ → Option α}
    (hzero : ∀ q : ℚ, q ≤ 0 → f q = f 0)
    (hpos : ∀ T : ℚ, 0 ≤ T → BoundedOscillation (encodeTrace f) 0 T) :
    FiniteOscillation (encodeTrace f) := by
  intro a b
  obtain ⟨N, hN⟩ := hpos (max b 0) (le_max_right _ _)
  refine ⟨N+1, fun l hl hb => ?_⟩
  have htail : l.tail.length ≤ N := hN l.tail hl.tail (fun q hq =>
    ⟨(alternating_tail_pos hzero l hl q hq).le,
      (hb q (List.mem_of_mem_tail hq)).2.trans (le_max_left _ _)⟩)
  cases l <;> simp_all

end KM.Graphical.BlockRawOscillationGrid
