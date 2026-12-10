module

public import KM.Graphical.Arrows
public import KM.Graphical.CoalescingMaps
public import Mathlib.Data.List.Sort
public import Mathlib.Topology.Order.Cadlag

/-! Actual finite graphical drivers. Candidate arrows come from the shared
site-clock field. Only finitely many channels and epoch labels are retained.
The time window is `(s,T]`, and ties are processed in stable candidate-list
order. This finite driver restriction is not a killed or reflected finite
box, and no infinite-volume path or generator identification is asserted. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set
open scoped Topology
namespace KM.Graphical.FiniteFlow
open FiniteArrows

abbrev TimedArrow := ℝ × Arrow

/-- Process a fixed finite chronological list through time t, including all
arrows at t. The same list drives every starting point. -/
def eventPath (events : List TimedArrow) (x : ℤ) (t : ℝ) : ℤ :=
  run ((events.filter (fun a => decide (a.1 ≤ t))).map Prod.snd) x

theorem eventPath_monotone (events : List TimedArrow) (t : ℝ) :
    Monotone (fun x => eventPath events x t) := run_monotone _

/-- A sorted list decomposes into the past and the later events, including
simultaneous events together on the same side of the cut. -/
theorem filter_time_decomposition (events : List TimedArrow)
    (hsort : events.Pairwise (fun a b => a.1 ≤ b.1)) {s t : ℝ} (hst : s ≤ t) :
    events.filter (fun a => decide (a.1 ≤ t)) =
      events.filter (fun a => decide (a.1 ≤ s)) ++
        events.filter (fun a => decide (s < a.1 ∧ a.1 ≤ t)) := by
  induction events with
  | nil => rfl
  | cons a events ih =>
    rw [List.pairwise_cons] at hsort
    by_cases ha : a.1 ≤ s
    · have hat : a.1 ≤ t := ha.trans hst
      simp [ha, hat, not_lt_of_ge ha, ih hsort.2]
    · have hall (b : TimedArrow) (hb : b ∈ a :: events) : s < b.1 := by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact lt_of_not_ge ha
        · exact (lt_of_not_ge ha).trans_le (hsort.1 b hb)
      have hempty : (a :: events).filter (fun b => decide (b.1 ≤ s)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        simpa using not_le_of_gt (hall b hb)
      rw [hempty, List.nil_append]
      apply List.filter_congr
      intro b hb
      simp [hall b hb]

/-- Permanent coalescence at arbitrary real observation times for the
actual finite event path. -/
theorem eventPath_coalescence (events : List TimedArrow)
    (hsort : events.Pairwise (fun a b => a.1 ≤ b.1)) {x y : ℤ} {s t : ℝ}
    (hst : s ≤ t) (hmeet : eventPath events x s = eventPath events y s) :
    eventPath events x t = eventPath events y t := by
  unfold eventPath at *
  rw [filter_time_decomposition events hsort hst, List.map_append]
  exact permanent_coalescence _ _ hmeet

private theorem eventually_threshold_right (a t : ℝ) :
    ∀ᶠ u in 𝓝[>] t, (a ≤ u ↔ a ≤ t) := by
  by_cases h : a ≤ t
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact iff_of_true (h.trans (show t < u from hu).le) h
  · filter_upwards [Ioo_mem_nhdsGT (lt_of_not_ge h)] with u hu
    exact iff_of_false (not_le_of_gt hu.2) h

private theorem eventually_threshold_left (a t : ℝ) :
    ∀ᶠ u in 𝓝[<] t, (a ≤ u ↔ a < t) := by
  by_cases h : a < t
  · filter_upwards [Ioo_mem_nhdsLT h] with u hu
    exact iff_of_true hu.1.le h
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact iff_of_false (not_le_of_gt ((show u < t from hu).trans_le (le_of_not_gt h))) h

/-- Every finite event path is càdlàg, including simultaneous event clusters.
The value at a cluster time includes the entire cluster in its fixed order. -/
theorem eventPath_isCadlag (events : List TimedArrow) (x : ℤ) :
    IsCadlag (eventPath events x) := by
  constructor
  · intro t
    apply tendsto_const_nhds.congr'
    have he : ∀ᶠ u in 𝓝[>] t, ∀ a ∈ events, (a.1 ≤ u ↔ a.1 ≤ t) :=
      (events.finite_toSet.eventually_all).mpr (fun a _ => eventually_threshold_right a.1 t)
    filter_upwards [he] with u hu
    unfold eventPath
    congr 2
    exact (List.filter_congr (fun a ha => by simp [hu a ha])).symm
  · intro t
    refine ⟨run ((events.filter (fun a => decide (a.1 < t))).map Prod.snd) x,
      tendsto_const_nhds.congr' ?_⟩
    have he : ∀ᶠ u in 𝓝[<] t, ∀ a ∈ events, (a.1 ≤ u ↔ a.1 < t) :=
      (events.finite_toSet.eventually_all).mpr (fun a _ => eventually_threshold_left a.1 t)
    filter_upwards [he] with u hu
    unfold eventPath
    congr 2
    exact (List.filter_congr (fun a ha => by simp [hu a ha])).symm

/-- Finite-event flow from u to t; the initial-time arrows are excluded and
the terminal-time arrows are included. All times use one fixed master list. -/
def eventFlow (events : List TimedArrow) (u t : ℝ) (x : ℤ) : ℤ :=
  eventPath (events.filter (fun a => decide (u < a.1))) x t

@[simp] theorem eventFlow_same_time (events : List TimedArrow) (u : ℝ) (x : ℤ) :
    eventFlow events u u x = x := by
  have he : (events.filter (fun a => decide (u < a.1))).filter
      (fun a => decide (a.1 ≤ u)) = [] := by
    rw [List.filter_filter]
    apply List.filter_eq_nil_iff.mpr
    intro a _
    simp
  simp only [eventFlow, eventPath, he, List.map_nil, run_nil]

/-- The deterministic flow identity on a fixed finite driver. -/
theorem eventFlow_comp (events : List TimedArrow)
    (hsort : events.Pairwise (fun a b => a.1 ≤ b.1)) {u s t : ℝ}
    (hus : u ≤ s) (hst : s ≤ t) (x : ℤ) :
    eventFlow events u t x = eventFlow events s t (eventFlow events u s x) := by
  have hd := filter_time_decomposition (events.filter (fun a => decide (u < a.1)))
    (hsort.filter _) hst
  unfold eventFlow eventPath
  rw [hd, List.map_append, run_append]
  congr 2
  rw [List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro a _
  by_cases hu : u < a.1
  · simp [hu, Bool.and_comm]
  · have hs : ¬ s < a.1 := by linarith
    simp [hu, hs]

theorem eventFlow_isCadlag (events : List TimedArrow) (u : ℝ) (x : ℤ) :
    IsCadlag (fun t => eventFlow events u t x) := eventPath_isCadlag _ x

/-- One actual shared-clock channel and one of its epoch labels. -/
abbrev Key := Index × ℕ

/-- Finite site channels include both directions and both time half-lines. -/
def siteChannels (sites : Finset ℤ) : Finset Index :=
  sites.product ((Finset.univ : Finset KM.Direction).product (Finset.univ : Finset Bool))

/-- The first N labels of each selected site channel, without repetition. -/
def candidateKeys (sites : Finset ℤ) (N : ℕ) : List Key :=
  ((siteChannels sites).product (Finset.range N)).toList

/-- Signed epoch before rate/exceptional-sample erasure. -/
def keyTime (ω : Sample) (k : Key) : ℝ :=
  if k.1.2.2 then DetStructures.Path.Clock.epoch (ω k.1) (k.2 + 1)
  else -DetStructures.Path.Clock.epoch (ω k.1) (k.2 + 1)

def keyArrow (k : Key) : Arrow := ⟨k.1.1, k.1.2.1⟩

/-- This is precisely the non-erasure condition in `arrowTime`. -/
def keyEnabled (R : Rates) (ω : Sample) (k : Key) : Prop :=
  0 < channelRate R k.1.1 k.1.2.1 ∧ DetStructures.Path.Clock.GoodClock (ω k.1)

theorem key_arrowTime (R : Rates) (ω : Sample) (k : Key) (hk : keyEnabled R ω k) :
    arrowTime R ω k.1.1 k.1.2.1 k.1.2.2 k.2 = some (keyTime ω k) := by
  change 0 < channelRate R k.1.1 k.1.2.1 ∧
    DetStructures.Path.Clock.GoodClock (ω k.1) at hk
  simp only [arrowTime, ite_eq_left hk, keyTime]

theorem measurable_keyTime (k : Key) : Measurable (fun ω : Sample => keyTime ω k) := by
  unfold keyTime
  split_ifs
  · exact (DetStructures.Path.Clock.measurable_epoch _).comp (measurable_pi_apply _)
  · exact ((DetStructures.Path.Clock.measurable_epoch _).comp (measurable_pi_apply _)).neg

theorem measurableSet_keyEnabled (R : Rates) (k : Key) :
    MeasurableSet {ω : Sample | keyEnabled R ω k} := by
  by_cases hr : 0 < channelRate R k.1.1 k.1.2.1
  · simpa [keyEnabled, hr] using
      DetStructures.Path.Clock.measurableSet_goodClock.preimage (measurable_pi_apply k.1)
  · simp [keyEnabled, hr]

/-- Good-clock epochs identify their labels from the timed site/direction
arrow. This rules out repetitions caused by multiple labels of one channel. -/
theorem key_event_injective (R : Rates) (ω : Sample) {k l : Key}
    (hk : keyEnabled R ω k) (hl : keyEnabled R ω l)
    (heq : (keyTime ω k, keyArrow k) = (keyTime ω l, keyArrow l)) : k = l := by
  rcases k with ⟨⟨x, dir, future⟩, n⟩
  rcases l with ⟨⟨y, edir, efuture⟩, m⟩
  have hsite : x = y := congrArg (fun a : TimedArrow => a.2.site) heq
  have hdir : dir = edir := congrArg (fun a : TimedArrow => a.2.direction) heq
  subst y
  subst edir
  have ht := congrArg Prod.fst heq
  cases future <;> cases efuture
  · have he : DetStructures.Path.Clock.epoch (ω (x, dir, false)) (n + 1) =
        DetStructures.Path.Clock.epoch (ω (x, dir, false)) (m + 1) := by
      simpa only [keyTime, Bool.false_eq_true, ↓reduceIte, neg_inj] using ht
    have hnm := (DetStructures.Path.Clock.strictMono_epoch hk.2.1).injective he
    congr 2
    omega
  · have hn := epoch_pos hk.2 n
    have hm := epoch_pos hl.2 m
    simp only [keyTime, Bool.false_eq_true, ↓reduceIte] at ht
    linarith
  · have hn := epoch_pos hk.2 n
    have hm := epoch_pos hl.2 m
    simp only [keyTime, Bool.false_eq_true, ↓reduceIte] at ht
    linarith
  · have he : DetStructures.Path.Clock.epoch (ω (x, dir, true)) (n + 1) =
        DetStructures.Path.Clock.epoch (ω (x, dir, true)) (m + 1) := by
      simpa only [keyTime, ↓reduceIte] using ht
    have hnm := (DetStructures.Path.Clock.strictMono_epoch hk.2.1).injective he
    congr 2
    omega

/-- Stable time sorting: ties retain their order in the supplied candidate
list. All selected events are actual, non-erased arrows in `(s,T]`. -/
def events (R : Rates) (keys : List Key) (s T : ℝ) (ω : Sample) : List TimedArrow :=
  (((List.finRange keys.length).insertionSort
      (fun i j => keyTime ω (keys.get i) ≤ keyTime ω (keys.get j))).filter
    (fun i => decide (keyEnabled R ω (keys.get i) ∧ s < keyTime ω (keys.get i) ∧
      keyTime ω (keys.get i) ≤ T))).map
    (fun i => (keyTime ω (keys.get i), keyArrow (keys.get i)))

theorem key_mem_events (R : Rates) (keys : List Key) (s T : ℝ) (ω : Sample)
    {k : Key} (hk : k ∈ keys) (he : keyEnabled R ω k)
    (hs : s < keyTime ω k) (hT : keyTime ω k ≤ T) :
    (keyTime ω k, keyArrow k) ∈ events R keys s T ω := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hk
  apply List.mem_map.mpr
  refine ⟨i, List.mem_filter.mpr ⟨by simp, ?_⟩, ?_⟩
  · simpa only [hi, decide_eq_true_eq] using And.intro he (And.intro hs hT)
  · rw [hi]

theorem mem_events_key (R : Rates) (keys : List Key) (s T : ℝ) (ω : Sample)
    {a : TimedArrow} (ha : a ∈ events R keys s T ω) :
    ∃ k ∈ keys, a = (keyTime ω k, keyArrow k) ∧ keyEnabled R ω k ∧
      s < keyTime ω k ∧ keyTime ω k ≤ T := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  exact ⟨keys.get i, List.get_mem keys i, rfl, of_decide_eq_true (List.mem_filter.mp hi).2⟩

/-- A candidate list without repeated labels yields no repeated events. -/
theorem events_nodup (R : Rates) (keys : List Key) (hkeys : keys.Nodup)
    (s T : ℝ) (ω : Sample) : (events R keys s T ω).Nodup := by
  unfold events
  apply List.Nodup.map_on
  · intro i hi j hj heq
    have hie := (of_decide_eq_true (List.mem_filter.mp hi).2).1
    have hje := (of_decide_eq_true (List.mem_filter.mp hj).2).1
    exact hkeys.injective_get (key_event_injective R ω hie hje heq)
  · exact ((List.perm_insertionSort _ _).nodup_iff.mpr (List.nodup_finRange _)).filter _

theorem events_filter_after (R : Rates) (keys : List Key) (s T u : ℝ) (ω : Sample) :
    (events R keys s T ω).filter (fun a => decide (u < a.1)) =
      events R keys (max s u) T ω := by
  unfold events
  rw [List.filter_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro i _
  simp only [Function.comp_apply, max_lt_iff, Bool.decide_and]
  ac_rfl

/-- Actual graphical evolution under a specified finite shared driver. -/
def process (R : Rates) (keys : List Key) (s T : ℝ) (x : ℤ) (t : ℝ)
    (ω : Sample) : ℤ := eventPath (events R keys s T ω) x t

theorem events_sorted (R : Rates) (keys : List Key) (s T : ℝ) (ω : Sample) :
    (events R keys s T ω).Pairwise (fun a b => a.1 ≤ b.1) := by
  unfold events
  rw [List.pairwise_map]
  exact (List.pairwise_insertionSort
    (fun i j => keyTime ω (keys.get i) ≤ keyTime ω (keys.get j)) _).filter _

theorem process_monotone (R : Rates) (keys : List Key) (s T t : ℝ) (ω : Sample) :
    Monotone (fun x => process R keys s T x t ω) := eventPath_monotone _ t

theorem process_coalescence (R : Rates) (keys : List Key) (s T : ℝ) (ω : Sample)
    {x y : ℤ} {u t : ℝ} (hut : u ≤ t)
    (hmeet : process R keys s T x u ω = process R keys s T y u ω) :
    process R keys s T x t ω = process R keys s T y t ω :=
  eventPath_coalescence _ (events_sorted R keys s T ω) hut hmeet

theorem process_isCadlag (R : Rates) (keys : List Key) (s T : ℝ) (x : ℤ) (ω : Sample) :
    IsCadlag (fun t => process R keys s T x t ω) := eventPath_isCadlag _ x

/-- Every selected event is an actual arrow in the requested time window. -/
theorem event_is_actual (R : Rates) (keys : List Key) (s T : ℝ) (ω : Sample)
    {a : TimedArrow} (ha : a ∈ events R keys s T ω) :
    s < a.1 ∧ a.1 ≤ T ∧ ArrowAt R ω a.2.site a.2.direction a.1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.mem_filter.mp hi).2
  refine ⟨h.2.1, h.2.2, ?_⟩
  exact ⟨(keys.get i).1.2.2, (keys.get i).2, key_arrowTime R ω _ h.1⟩

theorem process_before_start (R : Rates) (keys : List Key) (s T : ℝ)
    (x : ℤ) (ω : Sample) {t : ℝ} (ht : t ≤ s) : process R keys s T x t ω = x := by
  have he : (events R keys s T ω).filter (fun a => decide (a.1 ≤ t)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    have h := (event_is_actual R keys s T ω ha).1
    simpa using not_le_of_gt (ht.trans_lt h)
  simp [process, eventPath, he]

theorem process_after_end (R : Rates) (keys : List Key) (s T : ℝ)
    (x : ℤ) (ω : Sample) {t : ℝ} (ht : T ≤ t) :
    process R keys s T x t ω = run ((events R keys s T ω).map Prod.snd) x := by
  have he : (events R keys s T ω).filter (fun a => decide (a.1 ≤ t)) = events R keys s T ω := by
    apply List.filter_eq_self.mpr
    intro a ha
    simpa using ((event_is_actual R keys s T ω ha).2.1.trans ht)
  simp only [process, eventPath, he]

/-- The finite driver respects the original reflecting half-line wall:
arrows whose rates are zero or whose sources are outside the lattice were
erased before events were selected. -/
theorem events_halfLine (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (keys : List Key) (s T : ℝ) (ω : Sample) {a : TimedArrow}
    (ha : a ∈ events R keys s T ω) : OriginalHalfLineArrow a.2 := by
  have harrow := (event_is_actual R keys s T ω ha).2.2
  have hsite : 0 ≤ a.2.site := by
    by_contra h
    exact no_arrows_outside R ω a.2.site (by simpa [InLattice, hL] using h)
      a.2.direction a.1 harrow
  refine ⟨hsite, ?_⟩
  intro hdir
  have hne : a.2.site ≠ 0 := by
    intro hz
    have hn := no_down_arrows_at_wall R hR hL ω a.1
    apply hn
    simpa [hz, hdir] using harrow
  omega

theorem process_halfLine_nonneg (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (keys : List Key) (s T : ℝ) (ω : Sample)
    {x : ℤ} (hx : 0 ≤ x) (t : ℝ) : 0 ≤ process R keys s T x t ω := by
  apply run_nonneg _ _ hx
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact events_halfLine R hR hL keys s T ω (List.mem_filter.mp hb).1

/-- Finite Boolean comparisons suffice to execute sorting and event filtering. -/
abbrev Code (n : ℕ) := ((Fin n × Fin n) → Bool) × (Fin n → Bool)

private def executeCode (keys : List Key) (x : ℤ) (code : Code keys.length) : ℤ :=
  run ((((List.finRange keys.length).insertionSort (fun i j => code.1 (i, j) = true)).filter
    (fun i => code.2 i)).map (fun i => keyArrow (keys.get i))) x

private def sampleCode (R : Rates) (keys : List Key) (s T t : ℝ) (ω : Sample) : Code keys.length :=
  (fun ij => decide (keyTime ω (keys.get ij.1) ≤ keyTime ω (keys.get ij.2)),
   fun i => decide (keyEnabled R ω (keys.get i) ∧ s < keyTime ω (keys.get i) ∧
     keyTime ω (keys.get i) ≤ T ∧ keyTime ω (keys.get i) ≤ t))

private theorem process_eq_executeCode (R : Rates) (keys : List Key)
    (s T t : ℝ) (x : ℤ) (ω : Sample) :
    process R keys s T x t ω = executeCode keys x (sampleCode R keys s T t ω) := by
  simp only [process, eventPath, events, executeCode, sampleCode, decide_eq_true_eq]
  rw [List.filter_map, List.map_map, List.filter_filter]
  congr 2
  apply List.filter_congr
  intro i _
  simp only [Bool.decide_and, Function.comp_apply]
  ac_rfl

private theorem measurable_sampleCode (R : Rates) (keys : List Key) (s T t : ℝ) :
    Measurable (sampleCode R keys s T t) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro ij
    apply measurable_to_bool
    convert measurableSet_le (measurable_keyTime (keys.get ij.1))
      (measurable_keyTime (keys.get ij.2)) using 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_ofPred_eq]
  · apply Measurable.of_eval
    intro i
    apply measurable_to_bool
    convert (measurableSet_keyEnabled R (keys.get i)).inter
      ((measurableSet_lt (measurable_const (a := s)) (measurable_keyTime (keys.get i))).inter
        ((measurableSet_le (measurable_keyTime (keys.get i)) (measurable_const (a := T))).inter
          (measurableSet_le (measurable_keyTime (keys.get i)) (measurable_const (a := t))))) using 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
      Set.mem_inter_iff, Set.mem_ofPred_eq]

/-- Every time evaluation is measurable in the actual shared clock field. -/
theorem process_measurable (R : Rates) (keys : List Key) (s T t : ℝ) (x : ℤ) :
    Measurable (process R keys s T x t) := by
  have heq : process R keys s T x t = executeCode keys x ∘ sampleCode R keys s T t := by
    funext ω
    exact process_eq_executeCode R keys s T t x ω
  rw [heq]
  exact (measurable_of_countable (executeCode keys x)).comp (measurable_sampleCode R keys s T t)

/-- A measurable random whole path for the evaluation sigma algebra. Every
sample path is càdlàg by `process_isCadlag`. -/
def pathMap (R : Rates) (keys : List Key) (s T : ℝ) (x : ℤ) : Sample → (ℝ → ℤ) :=
  fun ω t => process R keys s T x t ω

theorem pathMap_measurable (R : Rates) (keys : List Key) (s T : ℝ) (x : ℤ) :
    Measurable (pathMap R keys s T x) := by
  exact Measurable.of_eval (fun t => process_measurable R keys s T t x)

/-- The actual finite graphical path law, pushed forward from all independent
site clocks; different starting sites are driven on this same space. -/
def pathLaw (R : Rates) (keys : List Key) (s T : ℝ) (x : ℤ) : Measure (ℝ → ℤ) :=
  (Graphical.law R).map (pathMap R keys s T x)

instance pathLaw_probability (R : Rates) (keys : List Key) (s T : ℝ) (x : ℤ) :
    IsProbabilityMeasure (pathLaw R keys s T x) := by
  unfold pathLaw
  infer_instance

/-- All active labels of any fixed channel in a bounded time window form
a finite set, even on exceptional samples because bad clocks are erased. -/
theorem finite_active_labels (R : Rates) (ω : Sample) (c : Index) (s T : ℝ) :
    Set.Finite {n : ℕ | keyEnabled R ω (c, n) ∧ s < keyTime ω (c, n) ∧
      keyTime ω (c, n) ≤ T} := by
  by_cases hg : 0 < channelRate R c.1 c.2.1 ∧ DetStructures.Path.Clock.GoodClock (ω c)
  · apply (finite_epoch_indices_below hg.2 (max (-s) T)).subset
    intro n hn
    change DetStructures.Path.Clock.epoch (ω c) (n + 1) ≤ max (-s) T
    rcases hn with ⟨_, hs, hT⟩
    unfold keyTime at hs hT
    split_ifs at hs hT
    · exact hT.trans (le_max_right _ _)
    · exact (le_of_lt (by linarith : DetStructures.Path.Clock.epoch (ω c) (n + 1) < -s)).trans
        (le_max_left _ _)
  · have he : {n : ℕ | keyEnabled R ω (c, n) ∧ s < keyTime ω (c, n) ∧
        keyTime ω (c, n) ≤ T} = ∅ := by
      ext n
      simp [keyEnabled, hg]
    rw [he]
    exact Set.finite_empty

/-- A finite family of channels has a uniform finite bound on every actual
epoch label appearing in the window. This is an exhaustion theorem, not an
assumption about a prospective path. -/
theorem exists_label_bound (R : Rates) (channels : Finset Index) (s T : ℝ) (ω : Sample) :
    ∃ N : ℕ, ∀ c ∈ channels, ∀ n : ℕ,
      keyEnabled R ω (c, n) → s < keyTime ω (c, n) → keyTime ω (c, n) ≤ T → n < N := by
  induction channels using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert c channels hc ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := (finite_active_labels R ω c s T).bddAbove
    refine ⟨max N (M + 1), ?_⟩
    intro d hd n hn hs ht
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact (Nat.lt_succ_of_le (hM ⟨hn, hs, ht⟩)).trans_le (le_max_right _ _)
    · exact (hN d hd n hn hs ht).trans_le (le_max_left _ _)

/-- Whether N contains every active epoch label of all selected channels. -/
def CompleteBound (R : Rates) (channels : Finset Index) (s T : ℝ)
    (ω : Sample) (N : ℕ) : Prop :=
  ∀ c ∈ channels, ∀ n : ℕ,
    keyEnabled R ω (c, n) → s < keyTime ω (c, n) → keyTime ω (c, n) ≤ T → n < N

/-- The smallest complete finite label bound, obtained from the actual clocks. -/
def labelBound (R : Rates) (channels : Finset Index) (s T : ℝ) (ω : Sample) : ℕ :=
  Nat.find (p := CompleteBound R channels s T ω) (exists_label_bound R channels s T ω)

theorem labelBound_complete (R : Rates) (channels : Finset Index) (s T : ℝ) (ω : Sample) :
    CompleteBound R channels s T ω (labelBound R channels s T ω) :=
  Nat.find_spec (p := CompleteBound R channels s T ω) (exists_label_bound R channels s T ω)

theorem measurableSet_CompleteBound (R : Rates) (channels : Finset Index) (s T : ℝ) (N : ℕ) :
    MeasurableSet {ω : Sample | CompleteBound R channels s T ω N} := by
  simp only [CompleteBound, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro c
  apply MeasurableSet.iInter
  intro hc
  apply MeasurableSet.iInter
  intro n
  by_cases hn : n < N
  · simp [hn]
  · have he : {ω : Sample | keyEnabled R ω (c, n) → s < keyTime ω (c, n) →
        keyTime ω (c, n) ≤ T → n < N} =
        {ω : Sample | keyEnabled R ω (c, n) ∧ s < keyTime ω (c, n) ∧
          keyTime ω (c, n) ≤ T}ᶜ := by
      ext ω
      simp [hn]
    rw [he]
    exact ((measurableSet_keyEnabled R (c, n)).inter
      ((measurableSet_lt measurable_const (measurable_keyTime (c, n))).inter
        (measurableSet_le (measurable_keyTime (c, n)) measurable_const))).compl

theorem labelBound_measurable (R : Rates) (channels : Finset Index) (s T : ℝ) :
    Measurable (labelBound R channels s T) :=
  measurable_find (p := fun ω n => CompleteBound R channels s T ω n)
    (exists_label_bound R channels s T) (measurableSet_CompleteBound R channels s T)

/-- The first-N driver has no repeated epoch labels. -/
theorem candidateKeys_nodup (sites : Finset ℤ) (N : ℕ) : (candidateKeys sites N).Nodup :=
  Finset.nodup_toList _

/-- The actual sorted list of every selected-site event in the horizon. -/
def siteEvents (R : Rates) (sites : Finset ℤ) (s T : ℝ) (ω : Sample) : List TimedArrow :=
  events R (candidateKeys sites (labelBound R (siteChannels sites) s T ω)) s T ω

theorem siteEvents_sorted (R : Rates) (sites : Finset ℤ) (s T : ℝ) (ω : Sample) :
    (siteEvents R sites s T ω).Pairwise (fun a b => a.1 ≤ b.1) := events_sorted R _ s T ω

theorem siteEvents_nodup (R : Rates) (sites : Finset ℤ) (s T : ℝ) (ω : Sample) :
    (siteEvents R sites s T ω).Nodup :=
  events_nodup R _ (candidateKeys_nodup sites _) s T ω

private theorem arrowTime_some_iff (R : Rates) (ω : Sample) (c : Index) (n : ℕ) (t : ℝ) :
    arrowTime R ω c.1 c.2.1 c.2.2 n = some t ↔
      keyEnabled R ω (c, n) ∧ keyTime ω (c, n) = t := by
  by_cases h : 0 < channelRate R c.1 c.2.1 ∧ DetStructures.Path.Clock.GoodClock (ω c)
  · simp [arrowTime, keyEnabled, keyTime, h]
  · simp [arrowTime, keyEnabled, h]

/-- Completeness: every actual arrow at a selected site in `(s,T]` is in the
finite driver, with no assumed truncation or nonexplosion premise. -/
theorem actual_mem_siteEvents (R : Rates) (sites : Finset ℤ) (s T : ℝ) (ω : Sample)
    {x : ℤ} (hx : x ∈ sites) {dir : KM.Direction} {t : ℝ}
    (hs : s < t) (hT : t ≤ T) (ha : ArrowAt R ω x dir t) :
    (t, (⟨x, dir⟩ : Arrow)) ∈ siteEvents R sites s T ω := by
  obtain ⟨future, n, hn⟩ := ha
  have h := (arrowTime_some_iff R ω (x, dir, future) n t).mp hn
  have hc : (x, dir, future) ∈ siteChannels sites := by simp [siteChannels, hx]
  have hb := labelBound_complete R (siteChannels sites) s T ω _ hc n h.1
    (by simpa [h.2] using hs) (by simpa [h.2] using hT)
  have hk : ((x, dir, future), n) ∈ candidateKeys sites (labelBound R (siteChannels sites) s T ω) := by
    simpa [candidateKeys] using And.intro hc hb
  have hm := key_mem_events R _ s T ω hk h.1
    (by simpa [h.2] using hs) (by simpa [h.2] using hT)
  simpa only [siteEvents, h.2, keyArrow] using hm

/-- The driver contains precisely all actual selected-site arrows in the
window. In particular it contains no invented boundary arrows. -/
theorem mem_siteEvents_iff (R : Rates) (sites : Finset ℤ) (s T : ℝ) (ω : Sample)
    (a : TimedArrow) : a ∈ siteEvents R sites s T ω ↔
      a.2.site ∈ sites ∧ s < a.1 ∧ a.1 ≤ T ∧
        ArrowAt R ω a.2.site a.2.direction a.1 := by
  constructor
  · intro ha
    obtain ⟨k, hk, heq, _⟩ := mem_events_key R _ s T ω ha
    have hsource : k.1.1 ∈ sites := by
      exact (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_toList.mp hk)).1).1
    have hevent := event_is_actual R _ s T ω ha
    refine ⟨?_, hevent.1, hevent.2.1, hevent.2.2⟩
    simpa only [heq, keyArrow] using hsource
  · rintro ⟨hsite, hs, hT, harrow⟩
    exact actual_mem_siteEvents R sites s T ω hsite hs hT harrow

/-- Exhaustive finite-site graphical evolution on a bounded horizon. The
finite bound is selected once from the whole horizon, and does not vary with
the observation time or the starting site. -/
def siteProcess (R : Rates) (sites : Finset ℤ) (s T : ℝ) (x : ℤ) (t : ℝ)
    (ω : Sample) : ℤ :=
  process R (candidateKeys sites (labelBound R (siteChannels sites) s T ω)) s T x t ω

theorem siteProcess_measurable (R : Rates) (sites : Finset ℤ) (s T t : ℝ) (x : ℤ) :
    Measurable (siteProcess R sites s T x t) := by
  unfold siteProcess labelBound
  exact Measurable.find
    (fun n => process_measurable R (candidateKeys sites n) s T t x)
    (measurableSet_CompleteBound R (siteChannels sites) s T)
    (exists_label_bound R (siteChannels sites) s T)

theorem siteProcess_isCadlag (R : Rates) (sites : Finset ℤ) (s T : ℝ)
    (x : ℤ) (ω : Sample) : IsCadlag (fun t => siteProcess R sites s T x t ω) :=
  process_isCadlag R _ s T x ω

theorem siteProcess_monotone (R : Rates) (sites : Finset ℤ) (s T t : ℝ) (ω : Sample) :
    Monotone (fun x => siteProcess R sites s T x t ω) := process_monotone R _ s T t ω

theorem siteProcess_coalescence (R : Rates) (sites : Finset ℤ) (s T : ℝ) (ω : Sample)
    {x y : ℤ} {u t : ℝ} (hut : u ≤ t)
    (hmeet : siteProcess R sites s T x u ω = siteProcess R sites s T y u ω) :
    siteProcess R sites s T x t ω = siteProcess R sites s T y t ω :=
  process_coalescence R _ s T ω hut hmeet

theorem siteProcess_initial (R : Rates) (sites : Finset ℤ) (s T : ℝ) (x : ℤ) (ω : Sample) :
    siteProcess R sites s T x s ω = x := process_before_start R _ s T x ω le_rfl

theorem siteProcess_halfLine_nonneg (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (sites : Finset ℤ) (s T : ℝ) (ω : Sample)
    {x : ℤ} (hx : 0 ≤ x) (t : ℝ) : 0 ≤ siteProcess R sites s T x t ω :=
  process_halfLine_nonneg R hR hL _ s T ω hx t

/-- Whole exhaustive finite-site path, with the evaluation sigma algebra. -/
def sitePathMap (R : Rates) (sites : Finset ℤ) (s T : ℝ) (x : ℤ) : Sample → (ℝ → ℤ) :=
  fun ω t => siteProcess R sites s T x t ω

theorem sitePathMap_measurable (R : Rates) (sites : Finset ℤ) (s T : ℝ) (x : ℤ) :
    Measurable (sitePathMap R sites s T x) :=
  Measurable.of_eval (fun t => siteProcess_measurable R sites s T t x)

/-- Actual finite-site graphical path law on a fixed bounded horizon. -/
def sitePathLaw (R : Rates) (sites : Finset ℤ) (s T : ℝ) (x : ℤ) : Measure (ℝ → ℤ) :=
  (Graphical.law R).map (sitePathMap R sites s T x)

instance sitePathLaw_probability (R : Rates) (sites : Finset ℤ) (s T : ℝ) (x : ℤ) :
    IsProbabilityMeasure (sitePathLaw R sites s T x) := by
  unfold sitePathLaw
  infer_instance

/-- The finite-site flow uses one exhaustive master driver on `(s,T]`.
Subinterval composition uses this same driver, including a common tie order. -/
def siteFlow (R : Rates) (sites : Finset ℤ) (s T u t : ℝ) (x : ℤ) (ω : Sample) : ℤ :=
  eventFlow (siteEvents R sites s T ω) u t x

theorem siteFlow_comp (R : Rates) (sites : Finset ℤ) (s T : ℝ) (ω : Sample)
    {u v t : ℝ} (huv : u ≤ v) (hvt : v ≤ t) (x : ℤ) :
    siteFlow R sites s T u t x ω =
      siteFlow R sites s T v t (siteFlow R sites s T u v x ω) ω :=
  eventFlow_comp _ (siteEvents_sorted R sites s T ω) huv hvt x

theorem siteFlow_same_time (R : Rates) (sites : Finset ℤ) (s T u : ℝ) (x : ℤ) (ω : Sample) :
    siteFlow R sites s T u u x ω = x := eventFlow_same_time _ u x

theorem siteFlow_monotone (R : Rates) (sites : Finset ℤ) (s T u t : ℝ) (ω : Sample) :
    Monotone (fun x => siteFlow R sites s T u t x ω) := eventPath_monotone _ t

theorem siteFlow_isCadlag (R : Rates) (sites : Finset ℤ) (s T u : ℝ) (x : ℤ) (ω : Sample) :
    IsCadlag (fun t => siteFlow R sites s T u t x ω) := eventFlow_isCadlag _ u x

private theorem siteFlow_eq_process (R : Rates) (sites : Finset ℤ)
    (s T u t : ℝ) (x : ℤ) (ω : Sample) :
    siteFlow R sites s T u t x ω =
      process R (candidateKeys sites (labelBound R (siteChannels sites) s T ω)) (max s u) T x t ω := by
  unfold siteFlow eventFlow siteEvents process
  rw [events_filter_after]

theorem siteFlow_measurable (R : Rates) (sites : Finset ℤ) (s T u t : ℝ) (x : ℤ) :
    Measurable (siteFlow R sites s T u t x) := by
  have heq : siteFlow R sites s T u t x = fun ω =>
      process R (candidateKeys sites (labelBound R (siteChannels sites) s T ω)) (max s u) T x t ω := by
    funext ω
    exact siteFlow_eq_process R sites s T u t x ω
  rw [heq]
  unfold labelBound
  exact Measurable.find
    (fun n => process_measurable R (candidateKeys sites n) (max s u) T t x)
    (measurableSet_CompleteBound R (siteChannels sites) s T)
    (exists_label_bound R (siteChannels sites) s T)

end KM.Graphical.FiniteFlow
