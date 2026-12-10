module
public import KM.Graphical.AuxiliaryDualClockLaw
public import KM.Graphical.NaturalGraphicalStabilization
public import KM.ReflectedDualNatural
/-! Pathwise comparison of the source killed dual with auxiliary reflecting
rates. The wall-killing arrow is retained in the source driver. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
namespace KM.Graphical.NaturalDualComparison
open FiniteArrows FiniteFlow InfiniteFlow AuxiliaryDualClockLaw ReflectedDualLyapunov

/-- Removing only down arrows from zero can only increase every endpoint. -/
theorem run_le_erase_wall (A : List Arrow) (x : ℤ) :
    run A x ≤ run (A.filter (fun a => decide (¬ (a.site=0 ∧ a.direction=.left)))) x := by
  induction A generalizing x with
  | nil => exact le_rfl
  | cons a A ih =>
    by_cases ha : a.site=0 ∧ a.direction=.left
    · have hdown : update a x ≤ x := by
        rcases a with ⟨z,d⟩
        rcases ha with ⟨rfl,rfl⟩
        simp only [update]
        split_ifs <;> omega
      have hp : decide (¬(a.site=0 ∧ a.direction=.left)) = false := by simp [ha]
      simpa only [List.filter_cons,hp,Bool.false_eq_true,↓reduceIte,run_cons] using
        (ih (update a x)).trans (run_monotone _ hdown)
    · have hp : decide (¬(a.site=0 ∧ a.direction=.left)) = true := by simp [ha]
      simpa only [List.filter_cons,hp,↓reduceIte,run_cons] using ih (update a x)

theorem reflected_arrow_iff (R : Rates) (hL : R.lattice=.halfLine) (ω : Sample)
    (z : ℤ) (d : Direction) (t : ℝ) :
    ArrowAt (reflectedDual R) ω z d t ↔
      ArrowAt (dualRates R) ω z d t ∧ ¬(z=0 ∧ d=.left) := by
  by_cases h : z=0 ∧ d=.left
  · rcases h with ⟨rfl,rfl⟩
    simp [ArrowAt,arrowTime,reflected_wall_rate]
  · simp only [h,not_false_eq_true,and_true]
    unfold ArrowAt arrowTime
    rw [channelRate_eq_away_wall R hL z d h]

theorem reflected_siteEvents_eq_filter (R : Rates) (hL : R.lattice=.halfLine)
    {ω : Sample} (hn : NoSimultaneous (dualRates R) ω) (sites : Finset ℤ) (s t : ℝ) :
    siteEvents (reflectedDual R) sites s t ω =
      (siteEvents (dualRates R) sites s t ω).filter
        (fun a => decide (¬(a.2.site=0 ∧ a.2.direction=.left))) := by
  apply actual_events_ext hn (siteEvents_nodup _ _ _ _ _)
    ((siteEvents_nodup _ _ _ _ _).filter _) (siteEvents_sorted _ _ _ _ _)
    ((siteEvents_sorted _ _ _ _ _).filter _)
  · intro e he
    exact reflected_arrow_subset R hL ω _ _ _ ((mem_siteEvents_iff _ _ _ _ _ e).mp he).2.2.2
  · intro e he
    exact ((mem_siteEvents_iff _ _ _ _ _ e).mp (List.mem_filter.mp he).1).2.2.2
  · intro e
    simp only [mem_siteEvents_iff,List.mem_filter,decide_eq_true_eq,reflected_arrow_iff R hL]
    tauto

/-- The actual source killed finite driver is dominated by the auxiliary
reflected driver using precisely the same clock sample. -/
theorem finite_dual_le_reflected (R : Rates) (hL : R.lattice=.halfLine)
    {ω : Sample} (hn : NoSimultaneous (dualRates R) ω)
    (sites : Finset ℤ) (s t : ℝ) (x : ℤ) :
    finite (dualRates R) sites s t x ω ≤ finite (reflectedDual R) sites s t x ω := by
  rw [DualInfiniteFlow.finite_eq_run_all,DualInfiniteFlow.finite_eq_run_all,
    reflected_siteEvents_eq_filter R hL hn]
  have hf : ((siteEvents (dualRates R) sites s t ω).map Prod.snd).filter
      (fun a => decide (¬(a.site=0 ∧ a.direction=.left))) =
      ((siteEvents (dualRates R) sites s t ω).filter
        (fun a => decide (¬(a.2.site=0 ∧ a.2.direction=.left)))).map Prod.snd := List.filter_map
  rw [← hf]
  exact run_le_erase_wall _ _

theorem source_dual_event_site_nonneg (R : Rates) (hL : R.lattice=.halfLine)
    (ω : Sample) (sites : Finset ℤ) (s t : ℝ) (e : TimedArrow)
    (he : e ∈ siteEvents (dualRates R) sites s t ω) : 0 ≤ e.2.site := by
  have ha := ((mem_siteEvents_iff _ _ _ _ _ e).mp he).2.2.2
  by_contra h
  apply no_arrows_outside (dualRates R) ω e.2.site _ e.2.direction e.1 ha
  simp [InLattice,dualRates,hL,not_le.mp h]

/-- Negative sites carry no source dual arrows, so the cemetery is fixed. -/
theorem finite_dual_cemetery (R : Rates) (hL : R.lattice=.halfLine)
    (ω : Sample) (sites : Finset ℤ) (s t : ℝ) :
    finite (dualRates R) sites s t (-1) ω = -1 := by
  rw [DualInfiniteFlow.finite_eq_run_all]
  apply run_fixes_negative
  · intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact source_dual_event_site_nonneg R hL ω sites s t e he
  · norm_num

/-- Killing never sends the actual source dual below its cemetery. -/
theorem finite_dual_ge_cemetery (R : Rates) (hL : R.lattice=.halfLine)
    (ω : Sample) (sites : Finset ℤ) (s t : ℝ) (x : ℤ) (hx : -1 ≤ x) :
    -1 ≤ finite (dualRates R) sites s t x ω := by
  rw [← finite_dual_cemetery R hL ω sites s t]
  exact finite_monotone _ _ _ _ _ hx

#print axioms finite_dual_le_reflected
#print axioms finite_dual_ge_cemetery
end KM.Graphical.NaturalDualComparison
