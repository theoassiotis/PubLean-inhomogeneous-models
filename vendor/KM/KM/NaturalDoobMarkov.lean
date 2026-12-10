module
public import KM.NaturalDoobPathFDD
public import KM.Graphical.NaturalKilledCemeteryMarkov

/-! Deterministic-time Markov property of the actual infinite canonical
original Doob process against its complete observable history. Whole-horizon
restriction identities and the literal terminal density transfer the actual
killed-process history bridge. No strong Markov or Skorokhod claim is used. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators
namespace KM.NaturalDoobMarkov
open Graphical NaturalKilledProcess UnboundedKilledPaths

abbrev History (n : ℕ) (s : ℝ≥0) := NaturalKilledCemeteryMarkov.KilledPastSpace (n+1) s

/-- The entire actual observable history on the closed nonnegative past. -/
def historyMap (n : ℕ) (s : ℝ≥0) (f : NaturalDoobHorizon.Sample n) : History n s :=
  fun u => PathSpace.eval u.val f

theorem historyMap_measurable (n : ℕ) (s : ℝ≥0) : Measurable (historyMap n s) :=
  Measurable.of_eval fun u => PathSpace.measurable_eval u.val

/-- Whole-horizon measure identity also determines the joint law of the
complete past and the terminal state. -/
theorem history_terminal_law (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) (s T : ℝ≥0) (hsT : s ≤ T) :
    (NaturalDoobPaths.pathLaw R hR hL hN n x).map
      (fun f => (historyMap n s f,PathSpace.eval T f)) =
    (NaturalDoobHorizon.law R hL n T x).map
      (fun f => (historyMap n s f,PathSpace.eval T f)) := by
  let project : (Set.Icc (0 : ℝ) (T : ℝ) → NaturalKilledProcess.State (n+1)) →
      History n s × NaturalKilledProcess.State (n+1) :=
    fun f => (fun u => f ⟨u.val,⟨u.val.2,by exact_mod_cast u.property.trans hsT⟩⟩,
      f ⟨T,⟨T.2,le_rfl⟩⟩)
  have hp : Measurable project :=
    (Measurable.of_eval fun u => measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have he := congrArg (fun μ : Measure (Set.Icc (0 : ℝ) (T : ℝ) → NaturalKilledProcess.State (n+1)) =>
      μ.map project) (NaturalDoobPathFDD.pathLaw_restriction_eq_horizon R hR hL hN n x T)
  rw [Measure.map_map hp (NaturalDoobHorizon.restrictPath_measurable n T),
    Measure.map_map hp (NaturalDoobHorizon.restrictPath_measurable n T)] at he
  exact he

/-- Event form of the complete past/terminal law identification. -/
theorem history_terminal_event (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) (s T : ℝ≥0) (hsT : s ≤ T)
    (A : Set (History n s)) (hA : MeasurableSet A) (y : NaturalKilledProcess.State (n+1)) :
    NaturalDoobPaths.pathLaw R hR hL hN n x {f | historyMap n s f ∈ A ∧ PathSpace.eval T f = y} =
      NaturalDoobHorizon.law R hL n T x {f | historyMap n s f ∈ A ∧ PathSpace.eval T f = y} := by
  have he := congrArg (fun μ : Measure (History n s × NaturalKilledProcess.State (n+1)) => μ (A ×ˢ {y}))
    (history_terminal_law R hR hL hN n x s T hsT)
  have hm := (historyMap_measurable n s).prodMk (PathSpace.measurable_eval T)
  rw [Measure.map_apply hm (hA.prod (measurableSet_singleton y)),
    Measure.map_apply hm (hA.prod (measurableSet_singleton y))] at he
  exact he

/-- The explicit terminal density is constant on each live terminal fibre,
for any measurable event of the entire actual càdlàg path. -/
theorem horizon_terminal_density_event (R : Rates) (hL : R.lattice = .halfLine)
    (n : ℕ) (T : ℝ) (x y : Chamber R.lattice (n+1))
    (B : Set (NaturalDoobHorizon.Sample n)) (hB : MeasurableSet B) :
    NaturalDoobHorizon.law R hL n T x (B ∩ {f | PathSpace.eval T f = some (chamberLive hL y)}) =
      ENNReal.ofReal (RecursiveHarmonic.original R hL n y / RecursiveHarmonic.original R hL n x) *
      cadlagLaw R (chamberNaturals x) (B ∩ {f | PathSpace.eval T f = some (chamberLive hL y)}) := by
  have hm : MeasurableSet (B ∩ {f : NaturalDoobHorizon.Sample n | PathSpace.eval T f = some (chamberLive hL y)}) :=
    hB.inter (measurableSet_eq_fun (PathSpace.measurable_eval T) measurable_const)
  rw [NaturalDoobHorizon.law,withDensity_apply _ hm]
  calc
    _ = ∫⁻ _ in B ∩ {f | PathSpace.eval T f = some (chamberLive hL y)},
        ENNReal.ofReal (RecursiveHarmonic.original R hL n y / RecursiveHarmonic.original R hL n x)
        ∂cadlagLaw R (chamberNaturals x) := by
      apply setLIntegral_congr_fun hm
      intro f hf
      exact NaturalDoobHorizon.density_of_endpoint R hL n T x y f hf.2
    _ = _ := by
      rw [lintegral_const]
      simp only [Measure.restrict_apply MeasurableSet.univ,univ_inter]

/-- Exact whole-history density transfer from the raw actual killed paths
at a terminal time containing the complete past event. -/
theorem global_history_terminal_density (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x y : Chamber R.lattice (n+1)) (s T : ℝ≥0) (hsT : s ≤ T)
    (A : Set (History n s)) (hA : MeasurableSet A) :
    NaturalDoobPaths.pathLaw R hR hL hN n x
      {f | historyMap n s f ∈ A ∧ PathSpace.eval T f = some (chamberLive hL y)} =
      ENNReal.ofReal (RecursiveHarmonic.original R hL n y / RecursiveHarmonic.original R hL n x) *
      cadlagLaw R (chamberNaturals x)
        {f | historyMap n s f ∈ A ∧ PathSpace.eval T f = some (chamberLive hL y)} := by
  rw [history_terminal_event R hR hL hN n x s T hsT A hA]
  exact horizon_terminal_density_event R hL n T x y ((historyMap n s) ⁻¹' A)
    ((historyMap_measurable n s) hA)

/-- Raw killed Markov bridge reindexed onto its genuine càdlàg path law.
The past event is the same complete observable path-history event as above. -/
theorem killed_cadlag_history_bridge (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x z y : Chamber R.lattice (n+1)) (s t : ℝ≥0)
    (A : Set (History n s)) (hA : MeasurableSet A) :
    cadlagLaw R (chamberNaturals x) {f | historyMap n s f ∈ A ∧
      PathSpace.eval s f = some (chamberLive hL z) ∧ PathSpace.eval ((s : ℝ)+t) f = some (chamberLive hL y)} =
    cadlagLaw R (chamberNaturals x) {f | historyMap n s f ∈ A ∧ PathSpace.eval s f = some (chamberLive hL z)} *
      ENNReal.ofReal (kmDet R false t z y) := by
  have h := NaturalKilledCemeteryMarkov.killed_past_event_bridge hR hL hN (n+1) s t x
    (some (chamberLive hL z)) (some (chamberLive hL y)) A hA
  have hm : MeasurableSet {f : NaturalDoobHorizon.Sample n | historyMap n s f ∈ A ∧
      PathSpace.eval s f = some (chamberLive hL z)} :=
    ((historyMap_measurable n s) hA).inter (measurableSet_eq_fun (PathSpace.measurable_eval s) measurable_const)
  have hme : MeasurableSet {f : NaturalDoobHorizon.Sample n | PathSpace.eval ((s : ℝ)+t) f = some (chamberLive hL y)} :=
    measurableSet_eq_fun (PathSpace.measurable_eval _) measurable_const
  rw [cadlagLaw,PathSpace.processLaw,Measure.map_apply
      (PathSpace.measurable_pathMap _ _ (process_measurable R _))
      (by convert hm.inter hme using 1; ext f; exact and_assoc.symm),
    Measure.map_apply (PathSpace.measurable_pathMap _ _ (process_measurable R _)) hm]
  change NaturalIndependentPaths.law R (n+1) {ω |
      NaturalKilledCemeteryMarkov.killedPastMap R (chamberNaturals x) s ω ∈ A ∧
      process R (chamberNaturals x) s ω = some (chamberLive hL z) ∧
      process R (chamberNaturals x) ((s : ℝ)+t) ω = some (chamberLive hL y)} =
    NaturalIndependentPaths.law R (n+1) {ω |
      NaturalKilledCemeteryMarkov.killedPastMap R (chamberNaturals x) s ω ∈ A ∧
      process R (chamberNaturals x) s ω = some (chamberLive hL z)} * _
  simpa only [NaturalKilledCemeteryMarkov.kernel,
    NaturalKilledCemeteryMarkov.liveChamber_chamberLive] using h

/-- Deterministic-time Markov property of the actual infinite canonical
original Doob process against ANY measurable event of its complete own
history. The current and next states are live source chambers. -/
theorem past_event_bridge (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x z y : Chamber R.lattice (n+1)) (s t : ℝ≥0)
    (A : Set (History n s)) (hA : MeasurableSet A) :
    NaturalDoobPaths.pathLaw R hR hL hN n x {f | historyMap n s f ∈ A ∧
      PathSpace.eval s f = some (chamberLive hL z) ∧ PathSpace.eval ((s : ℝ)+t) f = some (chamberLive hL y)} =
    NaturalDoobPaths.pathLaw R hR hL hN n x {f | historyMap n s f ∈ A ∧
      PathSpace.eval s f = some (chamberLive hL z)} * ENNReal.ofReal (DoobTransform.original R hL n t z y) := by
  let Az := A ∩ {p : History n s | p ⟨s,le_rfl⟩ = some (chamberLive hL z)}
  have hAz : MeasurableSet Az := hA.inter (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
  have ht := global_history_terminal_density R hR hL hN n x y s (s+t) (le_add_of_nonneg_right t.2) Az hAz
  have hs := global_history_terminal_density R hR hL hN n x z s s le_rfl A hA
  have he (μ : Measure (NaturalDoobHorizon.Sample n)) :
      μ {f | historyMap n s f ∈ Az ∧ PathSpace.eval ((s+t : ℝ≥0) : ℝ) f = some (chamberLive hL y)} =
      μ {f | historyMap n s f ∈ A ∧ PathSpace.eval s f = some (chamberLive hL z) ∧
        PathSpace.eval ((s : ℝ)+t) f = some (chamberLive hL y)} := by
    congr 1
    ext f
    change ((_ ∧ _) ∧ _) ↔ (_ ∧ _ ∧ _)
    exact and_assoc
  rw [he,he] at ht
  rw [ht,killed_cadlag_history_bridge R hR hL hN n x z y s t A hA]
  rw [hs]
  have hx := (RecursiveHarmonic.positive hR hL n).1 x
  have hz := (RecursiveHarmonic.positive hR hL n).1 z
  have hy := (RecursiveHarmonic.positive hR hL n).1 y
  have hratio : ENNReal.ofReal (RecursiveHarmonic.original R hL n y / RecursiveHarmonic.original R hL n x) *
        ENNReal.ofReal (kmDet R false t z y) =
      ENNReal.ofReal (RecursiveHarmonic.original R hL n z / RecursiveHarmonic.original R hL n x) *
        ENNReal.ofReal (DoobTransform.original R hL n t z y) := by
    rw [← ENNReal.ofReal_mul (div_nonneg hy.le hx.le),← ENNReal.ofReal_mul (div_nonneg hz.le hx.le)]
    congr 1
    simp only [DoobTransform.original,DoobTransform.scale]
    field_simp [hx.ne',hz.ne']
  calc
    _ = cadlagLaw R (chamberNaturals x) {f | historyMap n s f ∈ A ∧ PathSpace.eval s f = some (chamberLive hL z)} *
        (ENNReal.ofReal (RecursiveHarmonic.original R hL n y / RecursiveHarmonic.original R hL n x) *
          ENNReal.ofReal (kmDet R false t z y)) := by ac_rfl
    _ = _ := by rw [hratio]; ac_rfl


/-- Complete own-history Markov formula, with the current live state summed
out using the actual probability-one noncollision event. -/
theorem past_event_terminal_mass (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x y : Chamber R.lattice (n+1)) (s t : ℝ≥0)
    (A : Set (History n s)) (hA : MeasurableSet A) :
    NaturalDoobPaths.pathLaw R hR hL hN n x
      {f | historyMap n s f ∈ A ∧ PathSpace.eval ((s : ℝ)+t) f = some (chamberLive hL y)} =
      ∑' z : Chamber R.lattice (n+1),
        NaturalDoobPaths.pathLaw R hR hL hN n x
          {f | historyMap n s f ∈ A ∧ PathSpace.eval s f = some (chamberLive hL z)} *
            ENNReal.ofReal (DoobTransform.original R hL n t z y) := by
  let B := fun z : Chamber R.lattice (n+1) =>
    {f : NaturalDoobHorizon.Sample n | historyMap n s f ∈ A ∧
      PathSpace.eval s f = some (chamberLive hL z) ∧
        PathSpace.eval ((s : ℝ)+t) f = some (chamberLive hL y)}
  have hm (z : Chamber R.lattice (n+1)) : MeasurableSet (B z) :=
    ((historyMap_measurable n s) hA).inter
      ((measurableSet_eq_fun (PathSpace.measurable_eval s) measurable_const).inter
        (measurableSet_eq_fun (PathSpace.measurable_eval ((s : ℝ)+t)) measurable_const))
  have hd : Pairwise (fun z w : Chamber R.lattice (n+1) => Disjoint (B z) (B w)) := by
    intro z w hzw
    apply Set.disjoint_left.mpr
    intro f hz hw
    exact hzw (chamberLive_injective hL (n+1) (Option.some.inj (hz.2.1.symm.trans hw.2.1)))
  have he : {f : NaturalDoobHorizon.Sample n | historyMap n s f ∈ A ∧
      PathSpace.eval ((s : ℝ)+t) f = some (chamberLive hL y)} =ᵐ[NaturalDoobPaths.pathLaw R hR hL hN n x]
      (⋃ z, B z) := by
    filter_upwards [NaturalDoobPaths.ae_path_live R hR hL hN n x] with f hf
    apply propext
    constructor
    · intro h
      have hn := hf s s.2
      cases hz : PathSpace.eval s f with
      | none => exact (hn hz).elim
      | some z =>
        apply Set.mem_iUnion.mpr
        refine ⟨liveChamber hL z,h.1,?_,h.2⟩
        simp only [chamberLive_liveChamber,hz]
    · intro h
      obtain ⟨z,hz⟩ := Set.mem_iUnion.mp h
      exact ⟨hz.1,hz.2.2⟩
  rw [measure_congr he,measure_iUnion hd hm]
  exact tsum_congr (fun z => past_event_bridge R hR hL hN n x z y s t A hA)

/-- No cemetery alternative is omitted: under the actual global Doob law
its intersection with every own-history event has probability zero. -/
theorem past_event_cemetery_mass (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) (n : ℕ)
    (x : Chamber R.lattice (n+1)) (s t : ℝ≥0)
    (A : Set (History n s)) :
    NaturalDoobPaths.pathLaw R hR hL hN n x
      {f | historyMap n s f ∈ A ∧ PathSpace.eval ((s : ℝ)+t) f = none} = 0 := by
  have hz : NaturalDoobPaths.pathLaw R hR hL hN n x
      {f | PathSpace.eval ((s : ℝ)+t) f = none} = 0 := by
    have h := (NaturalDoobPaths.ae_path_live R hR hL hN n x).mono fun _ hf => hf ((s : ℝ)+t) (add_nonneg s.2 t.2)
    simpa only [not_not] using ae_iff.mp h
  exact measure_mono_null (fun _ h => h.2) hz

#print axioms history_terminal_law
#print axioms horizon_terminal_density_event
#print axioms killed_cadlag_history_bridge
#print axioms past_event_bridge
#print axioms past_event_terminal_mass
#print axioms past_event_cemetery_mass
end KM.NaturalDoobMarkov
