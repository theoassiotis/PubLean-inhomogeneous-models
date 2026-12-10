module

public import KM.Graphical.Arrows
public import DetStructures.Path.PoissonClock.Erlang

/-! Nonatomic epochs for the shared graphical clocks. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace KM.Graphical

theorem expMeasure_singleton (c t : ℝ) : expMeasure c {t} = 0 := by
  unfold expMeasure gammaMeasure
  exact measure_singleton _

theorem epoch_no_atom {c : ℝ} (hc : 0 < c) (n : ℕ) (t : ℝ) :
    DetStructures.Path.Clock.clockMeasure c
      {w | DetStructures.Path.Clock.epoch w (n + 1) = t} = 0 := by
  let := DetStructures.Path.Clock.clockMeasure_probability hc
  let := isProbabilityMeasure_expMeasure hc
  let A : Set (ℝ × ClockSpace) :=
    {p | p.1 + DetStructures.Path.Clock.epoch p.2 n = t}
  have hA : MeasurableSet A := by
    exact measurableSet_eq_fun
      (measurable_fst.add ((DetStructures.Path.Clock.measurable_epoch n).comp measurable_snd))
      measurable_const
  have hpre : (fun w : ClockSpace => (w 0, fun k => w (k + 1))) ⁻¹' A =
      {w | DetStructures.Path.Clock.epoch w (n + 1) = t} := by
    ext w
    simp only [mem_preimage, A, mem_ofPred_eq,
      DetStructures.Path.Clock.epoch_head_tail]
  rw [← hpre, ← Measure.map_apply (by fun_prop) hA]
  change (Measure.map _ (Measure.infinitePi (fun _ : ℕ => expMeasure c))) A = 0
  rw [
    DetStructures.Path.Clock.head_tail_map hc, Measure.prod_apply_symm hA]
  have hs : ∀ w : ClockSpace,
      (fun x : ℝ => (x, w)) ⁻¹' A = {t - DetStructures.Path.Clock.epoch w n} := by
    intro w
    ext x
    simp only [A, mem_preimage, mem_ofPred_eq, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  simp_rw [hs, expMeasure_singleton]
  simp

def signedEpoch (future : Bool) (w : ClockSpace) (n : ℕ) : ℝ :=
  if future then DetStructures.Path.Clock.epoch w (n + 1)
  else -DetStructures.Path.Clock.epoch w (n + 1)

theorem measurable_signedEpoch (future : Bool) (n : ℕ) :
    Measurable (fun w => signedEpoch future w n) := by
  cases future
  · exact (DetStructures.Path.Clock.measurable_epoch _).neg
  · exact DetStructures.Path.Clock.measurable_epoch _

theorem signedEpoch_no_atom {c : ℝ} (hc : 0 < c) (future : Bool)
    (n : ℕ) (t : ℝ) :
    DetStructures.Path.Clock.clockMeasure c {w | signedEpoch future w n = t} = 0 := by
  cases future
  · have he : {w : ClockSpace | signedEpoch false w n = t} =
        {w | DetStructures.Path.Clock.epoch w (n + 1) = -t} := by
      ext w
      simp only [signedEpoch, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq]
      constructor <;> intro h <;> linarith
    rw [he]
    exact epoch_no_atom hc n (-t)
  · exact epoch_no_atom hc n t

theorem distinct_clock_epochs_ne (R : Rates) {k l : Index} (hkl : k ≠ l)
    (n m : ℕ) :
    ∀ᵐ ω ∂law R, signedEpoch k.2.2 (ω k) n ≠ signedEpoch l.2.2 (ω l) m := by
  let A : Set (ClockSpace × ClockSpace) :=
    {p | signedEpoch k.2.2 p.1 n = signedEpoch l.2.2 p.2 m}
  have hA : MeasurableSet A :=
    measurableSet_eq_fun ((measurable_signedEpoch _ _).comp measurable_fst)
      ((measurable_signedEpoch _ _).comp measurable_snd)
  rw [ae_iff]
  simp only [not_not]
  change law R ((fun ω : Sample => (ω k, ω l)) ⁻¹' A) = 0
  rw [← Measure.map_apply (by fun_prop) hA]
  change ((Measure.infinitePi (clockLaw R)).map _) A = 0
  rw [Measure.infinitePi_map_eval_prod hkl, Measure.prod_apply_symm hA]
  have hs : ∀ w : ClockSpace, clockLaw R k ((fun v => (v, w)) ⁻¹' A) = 0 := by
    intro w
    exact signedEpoch_no_atom (samplingRate_pos _) k.2.2 n (signedEpoch l.2.2 w m)
  simp_rw [hs]
  simp

/-- Simultaneously for all distinct clock channels and all epoch labels.
Countability allows this single probability-one event. -/
theorem ae_distinct_clock_epochs (R : Rates) :
    ∀ᵐ ω ∂law R, ∀ k l : Index, k ≠ l → ∀ n m : ℕ,
      signedEpoch k.2.2 (ω k) n ≠ signedEpoch l.2.2 (ω l) m := by
  apply ae_all_iff.mpr
  intro k
  apply ae_all_iff.mpr
  intro l
  by_cases hkl : k = l
  · exact Filter.Eventually.of_forall fun _ h => False.elim (h hkl)
  · filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr
        (fun m => distinct_clock_epochs_ne R hkl n m))] with ω hω
    exact fun _ => hω

theorem arrowTime_some_signedEpoch {R : Rates} {ω : Sample} {x : ℤ}
    {dir : Direction} {future : Bool} {n : ℕ} {t : ℝ}
    (h : arrowTime R ω x dir future n = some t) :
    signedEpoch future (ω (x, dir, future)) n = t := by
  by_cases hg : 0 < channelRate R x dir ∧
      DetStructures.Path.Clock.GoodClock (ω (x, dir, future))
  · simpa only [arrowTime, ite_eq_left hg, Option.some.injEq, signedEpoch] using h
  · simp [arrowTime, hg] at h

def NoSimultaneous (R : Rates) (ω : Sample) : Prop :=
  ∀ x dir y other t, ArrowAt R ω x dir t → ArrowAt R ω y other t →
    x = y ∧ dir = other

/-- One probability-one event excludes all simultaneous arrows from distinct
site/direction channels, at every real time, rather than only each fixed time. -/
theorem ae_noSimultaneous (R : Rates) : ∀ᵐ ω ∂law R, NoSimultaneous R ω := by
  filter_upwards [ae_distinct_clock_epochs R] with ω hω
  intro x dir y other t hx hy
  obtain ⟨future, n, hn⟩ := hx
  obtain ⟨later, m, hm⟩ := hy
  have hk : (x, dir, future) = (y, other, later) := by
    by_contra hne
    exact hω _ _ hne n m
      ((arrowTime_some_signedEpoch hn).trans (arrowTime_some_signedEpoch hm).symm)
  exact ⟨congrArg Prod.fst hk, congrArg (fun k : Index => k.2.1) hk⟩

/-- A prescribed deterministic time is almost surely not an arrow time. -/
theorem measure_arrowAt_zero (R : Rates) (x : ℤ) (dir : Direction) (t : ℝ) :
    law R {ω | ArrowAt R ω x dir t} = 0 := by
  simp only [ArrowAt, Set.ofPred_exists]
  apply measure_iUnion_null
  intro future
  apply measure_iUnion_null
  intro n
  apply measure_mono_null (t := {ω : Sample |
    signedEpoch future (ω (x, dir, future)) n = t})
    (fun ω h => arrowTime_some_signedEpoch h)
  have hm := Measure.map_apply (μ := law R)
    (f := fun ω : Sample => ω (x, dir, future)) (measurable_pi_apply _)
    (s := {w : ClockSpace | signedEpoch future w n = t})
    (measurableSet_eq_fun (measurable_signedEpoch future n) (measurable_const (a := t)))
  rw [map_clock] at hm
  change law R ((fun ω : Sample => ω (x, dir, future)) ⁻¹'
    {w : ClockSpace | signedEpoch future w n = t}) = 0
  rw [← hm]
  exact signedEpoch_no_atom (samplingRate_pos _) future n t

end KM.Graphical
