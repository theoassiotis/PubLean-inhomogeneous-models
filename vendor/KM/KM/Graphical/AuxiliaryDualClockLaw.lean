module
public import KM.Graphical.FiniteClockLocality
public import KM.ReflectedDualLyapunov
/-! Quarantined auxiliary finite-clock comparison only. The source dual
is still killed at zero; no killed-alive mass or nonexplosion is asserted. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.AuxiliaryDualClockLaw
open DetStructures.Path.Clock ClockRenewal FiniteFlow InfiniteFlow FiniteClockLocality ReflectedDualLyapunov

def wallDown (k : Index) : Prop := k.1=0 ∧ k.2.1=.left

def eraseWallDown (ω : Sample) (k : Index) : ClockSpace :=
  if wallDown k then defaultClock else ω k

theorem eraseWallDown_measurable : Measurable eraseWallDown := by
  apply Measurable.of_eval
  intro k
  unfold eraseWallDown
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply k

theorem channelRate_eq_away_wall (R : Rates) (hL : R.lattice=.halfLine)
    (z : ℤ) (d : Direction) (h : ¬(z=0 ∧ d=.left)) :
    channelRate (dualRates R) z d=channelRate (reflectedDual R) z d := by
  cases d with
  | right =>
    simp [channelRate,dualRates,reflectedDual,hL]
    rfl
  | left =>
    have hz : z ≠ 0 := by simpa using h
    simp [channelRate,dualRates,reflectedDual,hL,hz]

@[simp] theorem reflected_wall_rate (R : Rates) : channelRate (reflectedDual R) 0 .left=0 := by
  simp [channelRate,reflectedDual,InLattice]

/-- The two actual product clock laws agree after erasing both time halves
of the single unused wall-down channel. -/
theorem map_eraseWallDown_eq (R : Rates) (hL : R.lattice=.halfLine) :
    (law (dualRates R)).map eraseWallDown=(law (reflectedDual R)).map eraseWallDown := by
  have hm : ∀ k : Index, Measurable (fun w : ClockSpace => if wallDown k then defaultClock else w) := by
    intro k
    split_ifs <;> first | exact measurable_const | exact measurable_id
  change (Measure.infinitePi (clockLaw (dualRates R))).map (fun ω k => if wallDown k then defaultClock else ω k)=
    (Measure.infinitePi (clockLaw (reflectedDual R))).map (fun ω k => if wallDown k then defaultClock else ω k)
  rw [Measure.infinitePi_map_pi (clockLaw (dualRates R)) hm,
    Measure.infinitePi_map_pi (clockLaw (reflectedDual R)) hm]
  congr 1
  funext k
  by_cases hk : wallDown k
  · simp only [hk,ite_true]
    rw [Measure.map_const,Measure.map_const]
    simp
  · simp only [hk,ite_false]
    unfold clockLaw
    rw [channelRate_eq_away_wall R hL k.1 k.2.1 hk]

/-- Erasing the wall-down clocks leaves every actual reflected arrow
unchanged, including off-support samples and both time directions. -/
theorem reflected_arrow_erase_iff (R : Rates) (ω : Sample) (z : ℤ) (d : Direction) (t : ℝ) :
    ArrowAt (reflectedDual R) (eraseWallDown ω) z d t ↔ ArrowAt (reflectedDual R) ω z d t := by
  by_cases h : z=0 ∧ d=.left
  · rcases h with ⟨rfl,rfl⟩
    simp [ArrowAt,arrowTime,reflected_wall_rate]
  · have he (b : Bool) : eraseWallDown ω (z,d,b)=ω (z,d,b) := by
      simp only [eraseWallDown,wallDown,h,ite_false]
    simp only [ArrowAt,arrowTime,he]

/-- Every reflected actual arrow is an actual source killed-dual arrow;
only the latter's wall-killing arrows have been removed. -/
theorem reflected_arrow_subset (R : Rates) (hL : R.lattice=.halfLine) (ω : Sample)
    (z : ℤ) (d : Direction) (t : ℝ) :
    ArrowAt (reflectedDual R) ω z d t → ArrowAt (dualRates R) ω z d t := by
  by_cases h : z=0 ∧ d=.left
  · rcases h with ⟨rfl,rfl⟩
    simp [ArrowAt,arrowTime,reflected_wall_rate]
  · rintro ⟨b,n,ha⟩
    refine ⟨b,n,?_⟩
    simpa only [arrowTime,channelRate_eq_away_wall R hL z d h] using ha

theorem noSimultaneous_reflected_of_dual (R : Rates) (hL : R.lattice=.halfLine) {ω : Sample}
    (hn : NoSimultaneous (dualRates R) ω) : NoSimultaneous (reflectedDual R) ω := by
  intro x d y e t hx hy
  exact hn x d y e t (reflected_arrow_subset R hL ω x d t hx) (reflected_arrow_subset R hL ω y e t hy)

/-- The complete finite auxiliary event driver is invariant under erased
wall clocks. Only its reference no-simultaneity event is used. -/
theorem reflected_siteEvents_erase (R : Rates) {ω : Sample} (hn : NoSimultaneous (reflectedDual R) ω)
    (sites : Finset ℤ) (t : ℝ) :
    siteEvents (reflectedDual R) sites 0 t (eraseWallDown ω)=siteEvents (reflectedDual R) sites 0 t ω := by
  symm
  apply actual_events_ext hn (siteEvents_nodup _ _ _ _ _) (siteEvents_nodup _ _ _ _ _)
    (siteEvents_sorted _ _ _ _ _) (siteEvents_sorted _ _ _ _ _)
  · intro e he
    exact ((mem_siteEvents_iff _ _ _ _ _ e).mp he).2.2.2
  · intro e he
    have hw := (mem_siteEvents_iff _ _ _ _ _ e).mp he
    exact (reflected_arrow_erase_iff R ω _ _ _).mp hw.2.2.2
  · intro e
    simp only [mem_siteEvents_iff,reflected_arrow_erase_iff]

theorem reflected_trajectory_erase (R : Rates) {ω : Sample} (hn : NoSimultaneous (reflectedDual R) ω)
    (sites : Finset ℤ) (x : ℤ) :
    trajectory (reflectedDual R) sites x (eraseWallDown ω)=trajectory (reflectedDual R) sites x ω := by
  funext t
  rw [trajectory,trajectory,DualInfiniteFlow.finite_eq_run_all,DualInfiniteFlow.finite_eq_run_all,
    reflected_siteEvents_erase R hn]

/-- Actual whole finite auxiliary trajectory law is unchanged when its
clock field is sampled with the source killed-dual clocks. This says nothing
about the killed dual's own trajectory law or its alive mass. -/
theorem reflected_trajectoryLaw_under_dual_eq (R : Rates) (hL : R.lattice=.halfLine)
    (sites : Finset ℤ) (x : ℤ) :
    (law (dualRates R)).map (trajectory (reflectedDual R) sites x)=
      (law (reflectedDual R)).map (trajectory (reflectedDual R) sites x) := by
  have hl : trajectory (reflectedDual R) sites x =ᵐ[law (dualRates R)]
      fun ω => trajectory (reflectedDual R) sites x (eraseWallDown ω) := by
    filter_upwards [ae_noSimultaneous (dualRates R)] with ω hn
    exact (reflected_trajectory_erase R (noSimultaneous_reflected_of_dual R hL hn) sites x).symm
  have hr : trajectory (reflectedDual R) sites x =ᵐ[law (reflectedDual R)]
      fun ω => trajectory (reflectedDual R) sites x (eraseWallDown ω) := by
    filter_upwards [ae_noSimultaneous (reflectedDual R)] with ω hn
    exact (reflected_trajectory_erase R hn sites x).symm
  calc
    _ = (law (dualRates R)).map (fun ω => trajectory (reflectedDual R) sites x (eraseWallDown ω)) := Measure.map_congr hl
    _ = ((law (dualRates R)).map eraseWallDown).map (trajectory (reflectedDual R) sites x) :=
      (Measure.map_map (trajectory_measurable _ _ _) eraseWallDown_measurable).symm
    _ = ((law (reflectedDual R)).map eraseWallDown).map (trajectory (reflectedDual R) sites x) := by
      rw [map_eraseWallDown_eq R hL]
    _ = (law (reflectedDual R)).map (fun ω => trajectory (reflectedDual R) sites x (eraseWallDown ω)) :=
      Measure.map_map (trajectory_measurable _ _ _) eraseWallDown_measurable
    _ = _ := (Measure.map_congr hr).symm

end KM.Graphical.AuxiliaryDualClockLaw
