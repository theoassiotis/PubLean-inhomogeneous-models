module

public import KM.Graphical.ClockRenewal
public import KM.Graphical.SiegmundFlow

/-! Positive-time stationarity of the actual graphical flow. Future
half-clocks are replaced by their actual residual clocks; negative
half-clocks are retained. This is a future-window transformation, not a
physical translation of the entire two-sided arrow field. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
namespace KM.Graphical.FlowShift
open DetStructures.Path.Clock ClockRenewal FiniteArrows FiniteFlow InfiniteFlow

/-- Residualize each future channel, retaining every negative half-clock. -/
def futureSample (s : ℝ) (ω : Sample) (k : Index) : ClockSpace :=
  if k.2.2 then residual s (ω k) else ω k

theorem futureSample_measurable (s : ℝ) : Measurable (futureSample s) := by
  apply measurable_pi_iff.mpr
  intro k
  unfold futureSample
  split_ifs
  · exact (residual_measurable s).comp (measurable_pi_apply k)
  · exact measurable_pi_apply k

/-- The transformation preserves the actual product law of all channels. -/
theorem map_futureSample (R : Rates) {s : ℝ} (hs : 0 ≤ s) :
    (law R).map (futureSample s) = law R := by
  change (Measure.infinitePi (clockLaw R)).map
    (fun ω k => if k.2.2 then residual s (ω k) else ω k) = Measure.infinitePi (clockLaw R)
  have hm : ∀ k : Index, Measurable (fun w : ClockSpace => if k.2.2 then residual s w else w) := by
    intro k
    cases hb : k.2.2
    · simp only [Bool.false_eq_true,↓reduceIte]
      exact measurable_id
    · simp only [↓reduceIte]
      exact residual_measurable s
  calc
    _ = Measure.infinitePi (fun k => (clockLaw R k).map
        (fun w => if k.2.2 then residual s w else w)) :=
      Measure.infinitePi_map_pi (clockLaw R) hm
    _ = _ := by
      congr 1
      funext k
      cases hb : k.2.2
      · simp only [Bool.false_eq_true,↓reduceIte]
        exact Measure.map_id
      · simp only [↓reduceIte,clockLaw]
        exact map_residual (samplingRate_pos _) hs

/-- At a strictly positive time only the future half-clock can supply
an actual arrow. -/
theorem positive_arrow_iff {R : Rates} {ω : Sample} {x : ℤ} {dir : Direction} {u : ℝ}
    (hu : 0 < u) (hg : GoodClock (ω (x,dir,true))) :
    ArrowAt R ω x dir u ↔ 0 < channelRate R x dir ∧
      ∃ n : ℕ, epoch (ω (x,dir,true)) (n+1) = u := by
  constructor
  · rintro ⟨b,n,hn⟩
    by_cases he : 0 < channelRate R x dir ∧ GoodClock (ω (x,dir,b))
    · rw [arrowTime,ite_eq_left he] at hn
      have ht := Option.some.inj hn
      cases b with
      | false =>
        have hp := epoch_pos he.2 n
        simp only [Bool.false_eq_true,↓reduceIte] at ht
        linarith
      | true => exact ⟨he.1,n,ht⟩
    · simp [arrowTime,he] at hn
  · rintro ⟨hr,n,hn⟩
    exact ⟨true,n,by simp only [arrowTime,hr,hg,and_self,hn,↓reduceIte]⟩

/-- Residual epochs are exactly the future original epochs, with their
actual count-based label shift. -/
theorem residual_epoch_iff {s u : ℝ} {ω : Space} (_hs : 0 ≤ s) (hu : 0 < u)
    (hω : GoodClock ω) :
    (∃ n : ℕ, epoch (residual s ω) (n+1) = u) ↔
      ∃ m : ℕ, epoch ω (m+1) = s+u := by
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨count s ω+n,?_⟩
    rw [epoch_residual_succ] at hn
    linarith
  · rintro ⟨m,hm⟩
    have hle : count s ω ≤ m := (count_le_iff hω m).mpr (by rw [hm]; linarith)
    refine ⟨m-count s ω,?_⟩
    rw [epoch_residual_succ,show count s ω+(m-count s ω)+1=m+1 by omega,hm]
    ring

/-- Exact positive-time correspondence of actual arrows under the
future-window transformation. No deterministic endpoint is discarded. -/
theorem arrow_futureSample_iff {R : Rates} {ω : Sample} {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u)
    (hg : ∀ k, GoodClock (ω k)) (x : ℤ) (dir : Direction) :
    ArrowAt R (futureSample s ω) x dir u ↔ ArrowAt R ω x dir (s+u) := by
  have hfuture : futureSample s ω (x,dir,true) = residual s (ω (x,dir,true)) := by
    simp only [futureSample,↓reduceIte]
  rw [positive_arrow_iff hu (by rw [hfuture]; exact residual_good (hg _)),
    positive_arrow_iff (show 0 < s+u by linarith) (hg _),hfuture]
  exact and_congr_right fun _ => residual_epoch_iff hs hu (hg _)

/-- Translate a future-window event back to its original time. -/
def translateEvent (s : ℝ) (a : TimedArrow) : TimedArrow := (s+a.1,a.2)

theorem translateEvent_injective (s : ℝ) : Function.Injective (translateEvent s) := by
  intro a b h
  have ht := congrArg Prod.fst h
  have ha := congrArg Prod.snd h
  exact Prod.ext (add_left_cancel ht) ha

                                                                        
                                               
theorem siteEvents_translation {R : Rates} {ω : Sample} {s a b : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hg : ∀ k, GoodClock (ω k)) (hn : NoSimultaneous R ω)
    (sites : Finset ℤ) :
    (siteEvents R sites a b (futureSample s ω)).map (translateEvent s) =
      siteEvents R sites (s+a) (s+b) ω := by
  have hm (e : TimedArrow) (he : e ∈ siteEvents R sites a b (futureSample s ω)) :
      0 < e.1 := ha.trans_lt ((mem_siteEvents_iff R sites a b (futureSample s ω) e).mp he).2.1
  apply actual_events_ext hn
    (List.Nodup.map (translateEvent_injective s) (siteEvents_nodup R sites a b _))
    (siteEvents_nodup R sites (s+a) (s+b) ω)
    ((siteEvents_sorted R sites a b (futureSample s ω)).map (translateEvent s)
      (fun e f hef => by dsimp [translateEvent]; linarith))
    (siteEvents_sorted R sites (s+a) (s+b) ω)
  · intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact (arrow_futureSample_iff hs (hm f hf) hg f.2.site f.2.direction).mp
      ((mem_siteEvents_iff R sites a b (futureSample s ω) f).mp hf).2.2.2
  · intro e he
    exact ((mem_siteEvents_iff R sites (s+a) (s+b) ω e).mp he).2.2.2
  · intro e
    constructor
    · intro he
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
      have hw := (mem_siteEvents_iff R sites a b (futureSample s ω) f).mp hf
      exact (mem_siteEvents_iff R sites (s+a) (s+b) ω _).mpr
        ⟨hw.1,(by dsimp [translateEvent]; linarith [hw.2.1]),
          (by dsimp [translateEvent]; linarith [hw.2.2.1]),
          (arrow_futureSample_iff hs (hm f hf) hg _ _).mp hw.2.2.2⟩
    · intro he
      have hw := (mem_siteEvents_iff R sites (s+a) (s+b) ω e).mp he
      have hpos : 0 < e.1-s := by linarith [hw.2.1]
      apply List.mem_map.mpr
      refine ⟨(e.1-s,e.2),?_,?_⟩
      · apply (mem_siteEvents_iff R sites a b (futureSample s ω) _).mpr
        refine ⟨hw.1,by linarith [hw.2.1],by linarith [hw.2.2.1],?_⟩
        apply (arrow_futureSample_iff hs hpos hg _ _).mpr
        simpa only [add_sub_cancel] using hw.2.2.2
      · exact Prod.ext (by dsimp [translateEvent]; ring) rfl

/-- Exact positive-time finite-volume flow translation. -/
theorem finite_translation {R : Rates} {ω : Sample} {s a b : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hg : ∀ k, GoodClock (ω k)) (hn : NoSimultaneous R ω)
    (sites : Finset ℤ) (x : ℤ) :
    finite R sites a b x (futureSample s ω) = finite R sites (s+a) (s+b) x ω := by
  rw [DualInfiniteFlow.finite_eq_run_all,DualInfiniteFlow.finite_eq_run_all,
    ← siteEvents_translation hs ha hg hn sites]
  simp only [List.map_map,Function.comp_def,translateEvent]

/-- The infinite-volume graphical flow itself translates on positive
time windows, proved by stabilization of the exact translated drivers. -/
theorem flow_translation {R : Rates} {ω : Sample} {s a b : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hg : ∀ k, GoodClock (ω k)) (hω : InfiniteFlow.Good R ω)
    (x : ℤ) : flow R a b x (futureSample s ω) = flow R (s+a) (s+b) x ω := by
  apply flow_eq_of_eventually
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_box_eq_flow hω (s+a) (s+b) x)
  exact ⟨N,fun n hn => (finite_translation hs ha hg hω.1 (box n) x).trans (hN n hn)⟩

/-- Translation holds on one common sample event for every nonnegative
shift, every nonnegative starting time, every end time and initial site. -/
theorem ae_flow_translation (E : BoundedPaths.Environment) :
    ∀ᵐ ω ∂law E.rates, ∀ s a b : ℝ, 0 ≤ s → 0 ≤ a → ∀ x,
      flow E.rates a b x (futureSample s ω) = flow E.rates (s+a) (s+b) x ω := by
  filter_upwards [ae_all_good E.rates,InfiniteFlow.ae_good E] with ω hg hω
  exact fun s a b hs ha x => flow_translation hs ha hg hω x

/-- Positive-time homogeneity of the actual graphical transition measures.
This is derived from a law-preserving clock transformation, not postulated
as a semigroup or Markov property. -/
theorem transition_stationary (E : BoundedPaths.Environment) {s a : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (b : ℝ) (x : ℤ) :
    SiegmundFlow.transition E.rates (s+a) (s+b) x =
      SiegmundFlow.transition E.rates a b x := by
  have he : (fun ω => flow E.rates a b x (futureSample s ω)) =ᵐ[law E.rates]
      flow E.rates (s+a) (s+b) x := by
    filter_upwards [ae_flow_translation E] with ω hω
    exact hω s a b hs ha x
  unfold SiegmundFlow.transition
  calc
    _ = (law E.rates).map (flow E.rates a b x ∘ futureSample s) := Measure.map_congr he.symm
    _ = ((law E.rates).map (futureSample s)).map (flow E.rates a b x) :=
      (Measure.map_map (flow_measurable E.rates a b x) (futureSample_measurable s)).symm
    _ = _ := by rw [map_futureSample E.rates hs]

/-- Every nonnegative-start graphical transition has the same law as the
zero-start transition of the same duration. -/
theorem transition_from_zero (E : BoundedPaths.Environment) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) (x : ℤ) :
    SiegmundFlow.transition E.rates s (s+t) x = SiegmundFlow.transition E.rates 0 t x := by
  simpa only [add_zero] using transition_stationary E hs (show (0 : ℝ) ≤ 0 by rfl) t x

/-- All nonnegative starting and observation times on one graphical sample. -/
def positiveFlowMap (R : Rates) : Sample → (ℝ≥0 → ℝ≥0 → ℤ → ℤ) :=
  fun ω a b x => flow R a b x ω

def shiftedPositiveFlowMap (R : Rates) (s : ℝ) : Sample → (ℝ≥0 → ℝ≥0 → ℤ → ℤ) :=
  fun ω a b x => flow R (s+a) (s+b) x ω

theorem positiveFlowMap_measurable (R : Rates) : Measurable (positiveFlowMap R) :=
  Measurable.of_eval fun a => Measurable.of_eval fun b =>
    Measurable.of_eval fun x => flow_measurable R a b x

theorem shiftedPositiveFlowMap_measurable (R : Rates) (s : ℝ) :
    Measurable (shiftedPositiveFlowMap R s) :=
  Measurable.of_eval fun a => Measurable.of_eval fun b =>
    Measurable.of_eval fun x => flow_measurable R (s+a) (s+b) x

/-- The complete positive-time flow field is stationary in distribution,
including its joint coupling over all initial sites and starting times. -/
theorem positiveFlowMap_stationary (E : BoundedPaths.Environment) {s : ℝ} (hs : 0 ≤ s) :
    (law E.rates).map (shiftedPositiveFlowMap E.rates s) =
      (law E.rates).map (positiveFlowMap E.rates) := by
  have he : (positiveFlowMap E.rates ∘ futureSample s) =ᵐ[law E.rates]
      shiftedPositiveFlowMap E.rates s := by
    filter_upwards [ae_flow_translation E] with ω hω
    funext a b x
    exact hω s a b hs a.2 x
  calc
    _ = (law E.rates).map (positiveFlowMap E.rates ∘ futureSample s) := Measure.map_congr he.symm
    _ = ((law E.rates).map (futureSample s)).map (positiveFlowMap E.rates) :=
      (Measure.map_map (positiveFlowMap_measurable E.rates) (futureSample_measurable s)).symm
    _ = _ := by rw [map_futureSample E.rates hs]

end KM.Graphical.FlowShift
