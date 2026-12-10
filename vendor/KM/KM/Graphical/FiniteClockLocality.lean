module
public import KM.Graphical.FiniteGraphicalLaw
/-! Actual finite-driver whole-trajectory locality in the source channel
rates. No rate sign, global bound or nonexplosion premise is imposed. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.FiniteClockLocality
open DetStructures.Path.Clock ClockRenewal FiniteFlow InfiniteFlow FutureFlowIndependence

def localSample (sites : Finset ℤ) (ω : Sample) (k : Index) : ClockSpace :=
  if k.1 ∈ sites then ω k else defaultClock

theorem localSample_measurable (sites : Finset ℤ) : Measurable (localSample sites) := by
  apply Measurable.of_eval
  intro k
  unfold localSample
  split_ifs
  · exact measurable_pi_apply k
  · exact measurable_const

/-- The actual retained finite clock-field distribution depends only on
the selected source channel rates. -/
theorem map_localSample_eq (R R' : Rates) (sites : Finset ℤ)
    (hr : ∀ z ∈ sites, ∀ d, channelRate R z d=channelRate R' z d) :
    (law R).map (localSample sites)=(law R').map (localSample sites) := by
  have hm : ∀ k : Index, Measurable (fun w : ClockSpace => if k.1 ∈ sites then w else defaultClock) := by
    intro k
    split_ifs <;> first | exact measurable_id | exact measurable_const
  change (Measure.infinitePi (clockLaw R)).map (fun ω k => if k.1 ∈ sites then ω k else defaultClock)=
    (Measure.infinitePi (clockLaw R')).map (fun ω k => if k.1 ∈ sites then ω k else defaultClock)
  rw [Measure.infinitePi_map_pi (clockLaw R) hm,Measure.infinitePi_map_pi (clockLaw R') hm]
  congr 1
  funext k
  by_cases hk : k.1 ∈ sites
  · simp only [hk,ite_true]
    unfold clockLaw
    rw [hr k.1 hk k.2.1]
  · simp only [hk,ite_false]
    rw [Measure.map_const,Measure.map_const]
    simp

theorem positive_arrow_congr_rates {R R' : Rates} {ω ν : Sample} {sites : Finset ℤ}
    (hr : ∀ z ∈ sites, ∀ d, channelRate R z d=channelRate R' z d)
    (he : ∀ z ∈ sites, ∀ d, ω (z,d,true)=ν (z,d,true))
    {z : ℤ} (hz : z ∈ sites) (d : Direction) {u : ℝ} (hu : 0 < u) :
    ArrowAt R ω z d u ↔ ArrowAt R' ν z d u := by
  rw [positive_arrow_iff_general hu,positive_arrow_iff_general hu,hr z hz d,he z hz d]

/-- Equality of selected source rates and actual positive clocks gives
literal equality of the complete finite drivers. Only the reference sample
needs no simultaneous arrows; no outside-clock regularity is required. -/
theorem siteEvents_congr_rates {R R' : Rates} {ω ν : Sample}
    (hn : NoSimultaneous R ω) (sites : Finset ℤ)
    (hr : ∀ z ∈ sites, ∀ d, channelRate R z d=channelRate R' z d)
    (he : ∀ z ∈ sites, ∀ d, ω (z,d,true)=ν (z,d,true)) (t : ℝ) :
    siteEvents R sites 0 t ω=siteEvents R' sites 0 t ν := by
  apply actual_events_ext hn (siteEvents_nodup _ _ _ _ _) (siteEvents_nodup _ _ _ _ _)
    (siteEvents_sorted _ _ _ _ _) (siteEvents_sorted _ _ _ _ _)
  · intro e he'
    exact ((mem_siteEvents_iff R sites 0 t ω e).mp he').2.2.2
  · intro e he'
    have hw := (mem_siteEvents_iff R' sites 0 t ν e).mp he'
    exact (positive_arrow_congr_rates hr he hw.1 e.2.direction hw.2.1).mpr hw.2.2.2
  · intro e
    simp only [mem_siteEvents_iff]
    constructor
    · rintro ⟨hz,h0,ht,ha⟩
      exact ⟨hz,h0,ht,(positive_arrow_congr_rates hr he hz e.2.direction h0).mp ha⟩
    · rintro ⟨hz,h0,ht,ha⟩
      exact ⟨hz,h0,ht,(positive_arrow_congr_rates hr he hz e.2.direction h0).mpr ha⟩

def trajectory (R : Rates) (sites : Finset ℤ) (x : ℤ) : Sample → (ℝ≥0 → ℤ) :=
  fun ω t => finite R sites 0 t x ω

theorem trajectory_measurable (R : Rates) (sites : Finset ℤ) (x : ℤ) :
    Measurable (trajectory R sites x) :=
  Measurable.of_eval fun t => finite_measurable R sites 0 t x

theorem trajectory_congr_rates {R R' : Rates} {ω ν : Sample}
    (hn : NoSimultaneous R ω) (sites : Finset ℤ)
    (hr : ∀ z ∈ sites, ∀ d, channelRate R z d=channelRate R' z d)
    (he : ∀ z ∈ sites, ∀ d, ω (z,d,true)=ν (z,d,true)) (x : ℤ) :
    trajectory R sites x ω=trajectory R' sites x ν := by
  funext t
  rw [trajectory,trajectory,DualInfiniteFlow.finite_eq_run_all,DualInfiniteFlow.finite_eq_run_all,
    siteEvents_congr_rates hn sites hr he]

/-- Whole finite-driver trajectory law depends only on its selected source
channel rates. The path space has the evaluation sigma algebra. -/
theorem trajectoryLaw_eq (R R' : Rates) (sites : Finset ℤ)
    (hr : ∀ z ∈ sites, ∀ d, channelRate R z d=channelRate R' z d) (x : ℤ) :
    (law R).map (trajectory R sites x)=(law R').map (trajectory R' sites x) := by
  have he (ω : Sample) : ∀ z ∈ sites, ∀ d,
      ω (z,d,true)=localSample sites ω (z,d,true) := by
    intro z hz d
    simp [localSample,hz]
  have hleft : trajectory R sites x =ᵐ[law R] fun ω => trajectory R' sites x (localSample sites ω) := by
    filter_upwards [ae_noSimultaneous R] with ω hn
    exact trajectory_congr_rates hn sites hr (he ω) x
  have hright : trajectory R' sites x =ᵐ[law R'] fun ω => trajectory R' sites x (localSample sites ω) := by
    filter_upwards [ae_noSimultaneous R'] with ω hn
    exact trajectory_congr_rates hn sites (fun z hz d => rfl) (he ω) x
  calc
    _ = (law R).map (fun ω => trajectory R' sites x (localSample sites ω)) := Measure.map_congr hleft
    _ = ((law R).map (localSample sites)).map (trajectory R' sites x) :=
      (Measure.map_map (trajectory_measurable R' sites x) (localSample_measurable sites)).symm
    _ = ((law R').map (localSample sites)).map (trajectory R' sites x) := by rw [map_localSample_eq R R' sites hr]
    _ = (law R').map (fun ω => trajectory R' sites x (localSample sites ω)) :=
      Measure.map_map (trajectory_measurable R' sites x) (localSample_measurable sites)
    _ = _ := (Measure.map_congr hright).symm

end KM.Graphical.FiniteClockLocality
