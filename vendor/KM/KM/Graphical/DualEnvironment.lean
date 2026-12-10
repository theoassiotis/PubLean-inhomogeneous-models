module

public import KM.Graphical.ClockRegularity

/-! The actual time-reversed shifted arrow environment from §2.2.
This is a law-preserving transformation of driving clocks; existence of the
full infinite graphical flow is a separate obligation. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory
namespace KM.Graphical

/-- A dual up arrow at x comes from an original down arrow at x+1;
a dual down arrow at x comes from an original up arrow at x. -/
def dualIndex : Index → Index
  | (x, .right, future) => (x + 1, .left, !future)
  | (x, .left, future) => (x, .right, !future)

theorem dualIndex_injective : Function.Injective dualIndex := by
  rintro ⟨x, dir, future⟩ ⟨y, other, later⟩ h
  cases dir <;> cases other <;> simp_all [dualIndex]

def dualSample (ω : Sample) : Sample := fun k => ω (dualIndex k)

theorem measurable_dualSample : Measurable dualSample := by
  fun_prop [dualSample]

theorem channelRate_dualIndex (R : Rates) (hR : PositiveRates R) (k : Index) :
    channelRate R (dualIndex k).1 (dualIndex k).2.1 =
      channelRate (dualRates R) k.1 k.2.1 := by
  rcases k with ⟨x, dir, future⟩
  cases hL : R.lattice with
  | bilateral => cases dir <;> simp [dualIndex, channelRate, dualRates, InLattice, hL]
  | halfLine =>
    cases dir with
    | left => rfl
    | right =>
      by_cases hx : 0 ≤ x
      · have hnext : 0 ≤ x + 1 := by omega
        simp [dualIndex, channelRate, dualRates, InLattice, hL, hx, hnext]
      · by_cases he : x = -1
        · subst x
          simp [dualIndex, channelRate, dualRates, InLattice, hL, hR.2.2 hL]
        · have hnext : ¬ 0 ≤ x + 1 := by omega
          simp [dualIndex, channelRate, dualRates, InLattice, hL, hx, hnext]

/-- The transformed clocks have exactly the dual clock law, including the
kill channel at zero. No reflecting-boundary predicate is imposed on the dual. -/
theorem map_dualSample (R : Rates) (hR : PositiveRates R) :
    (law R).map dualSample = law (dualRates R) := by
  change (Measure.infinitePi (clockLaw R)).map (fun ω k => ω (dualIndex k)) =
    Measure.infinitePi (clockLaw (dualRates R))
  rw [Measure.map_infinitePi_infinitePi_of_inj dualIndex_injective]
  congr 1
  funext k
  simp only [clockLaw, channelRate_dualIndex R hR k]

                                                                      
                                                                             
theorem arrowTime_dual (R : Rates) (hR : PositiveRates R) (ω : Sample)
    (k : Index) (n : ℕ) :
    arrowTime (dualRates R) (dualSample ω) k.1 k.2.1 k.2.2 n =
      (arrowTime R ω (dualIndex k).1 (dualIndex k).2.1 (dualIndex k).2.2 n).map
        (fun t => -t) := by
  have hr := channelRate_dualIndex R hR k
  rcases k with ⟨x, dir, future⟩
  cases dir <;> cases future <;>
    simp only [dualIndex, Bool.not_false, Bool.not_true] at hr ⊢ <;>
    simp [arrowTime, dualSample, dualIndex] <;>
    rw [← hr]

end KM.Graphical
