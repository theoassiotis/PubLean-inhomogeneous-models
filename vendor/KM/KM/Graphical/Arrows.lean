module

public import KM.Dynamics
public import DetStructures.Path.PoissonClock.Probability

/-! Shared two-sided site clocks for the graphical construction in §2.2 of
arXiv:1709.10444v2. This constructs the driving environment, not yet the
coalescing flow obtained by following its arrows. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators
namespace KM.Graphical

abbrev ClockSpace := DetStructures.Path.Clock.Space
abbrev Index := ℤ × Direction × Bool
abbrev Sample := Index → ClockSpace

/-- Channels outside the original lattice are empty. In particular the
half-line down channel at zero will have rate zero. -/
def channelRate (R : Rates) (x : ℤ) (dir : Direction) : ℝ :=
  if InLattice R.lattice x then
    match dir with | .right => R.birth x | .left => R.death x
  else 0

/-- A positive auxiliary rate for a channel with no actual arrows. Its
clock is erased by arrowTime, so no expMeasure 0 is used as a probability. -/
def samplingRate (r : ℝ) : ℝ := if 0 < r then r else 1

theorem samplingRate_pos (r : ℝ) : 0 < samplingRate r := by
  unfold samplingRate
  split_ifs with h
  · exact h
  · exact zero_lt_one

def clockLaw (R : Rates) (k : Index) : Measure ClockSpace :=
  DetStructures.Path.Clock.clockMeasure (samplingRate (channelRate R k.1 k.2.1))

instance clockLaw_probability (R : Rates) (k : Index) :
    IsProbabilityMeasure (clockLaw R k) :=
  DetStructures.Path.Clock.clockMeasure_probability (samplingRate_pos _)

/-- Independent clocks indexed by site, jump direction and time half-line.
There is no assumption of finite total rate across all sites. -/
def law (R : Rates) : Measure Sample := Measure.infinitePi (clockLaw R)

instance law_probability (R : Rates) : IsProbabilityMeasure (law R) := by
  unfold law
  infer_instance

theorem map_clock (R : Rates) (k : Index) :
    (law R).map (fun ω => ω k) = clockLaw R k :=
  Measure.infinitePi_map_eval _ k

theorem independent_clocks (R : Rates) :
    iIndepFun (fun k (ω : Sample) => ω k) (law R) :=
  iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)

theorem ae_all_good (R : Rates) :
    ∀ᵐ ω ∂law R, ∀ k, DetStructures.Path.Clock.GoodClock (ω k) := by
  apply ae_all_iff.mpr
  intro k
  apply ae_of_ae_map (measurable_pi_apply k).aemeasurable
  rw [map_clock]
  exact DetStructures.Path.Clock.ae_goodClock (samplingRate_pos _)

/-- true enumerates positive epochs; false their independent negative-time
counterparts. Epoch n+1 is used, so time zero itself is not an arrow.
Bad clocks are erased rather than used to define a possibly explosive path. -/
def arrowTime (R : Rates) (ω : Sample) (x : ℤ) (dir : Direction)
    (future : Bool) (n : ℕ) : Option ℝ :=
  if 0 < channelRate R x dir ∧
      DetStructures.Path.Clock.GoodClock (ω (x, dir, future)) then
    some (if future then DetStructures.Path.Clock.epoch (ω (x, dir, future)) (n + 1)
      else -DetStructures.Path.Clock.epoch (ω (x, dir, future)) (n + 1))
  else none

def ArrowAt (R : Rates) (ω : Sample) (x : ℤ) (dir : Direction) (t : ℝ) : Prop :=
  ∃ (future : Bool) (n : ℕ), arrowTime R ω x dir future n = some t

theorem no_arrows_of_nonpos (R : Rates) (ω : Sample) (x : ℤ) (dir : Direction)
    (h : channelRate R x dir ≤ 0) (t : ℝ) : ¬ ArrowAt R ω x dir t := by
  simp [ArrowAt, arrowTime, not_lt_of_ge h]

theorem no_arrows_outside (R : Rates) (ω : Sample) (x : ℤ)
    (hx : ¬ InLattice R.lattice x) (dir : Direction) (t : ℝ) :
    ¬ ArrowAt R ω x dir t :=
  no_arrows_of_nonpos R ω x dir (by simp [channelRate, hx]) t

theorem no_down_arrows_at_wall (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (ω : Sample) (t : ℝ) :
    ¬ ArrowAt R ω 0 .left t := by
  apply no_arrows_of_nonpos R ω 0 .left
  simp [channelRate, InLattice, hR.2.2 hL]

def NextArrow (R : Rates) (ω : Sample) (x : ℤ) (s t : ℝ) (dir : Direction) : Prop :=
  s < t ∧ ArrowAt R ω x dir t ∧
    ∀ u, s < u → u < t → ∀ e, ¬ ArrowAt R ω x e u

def LocallyFinite (R : Rates) (ω : Sample) : Prop :=
  ∀ (x : ℤ) (dir : Direction) (a b : ℝ),
    Set.Finite {t | a ≤ t ∧ t ≤ b ∧ ArrowAt R ω x dir t}

theorem finite_epoch_indices_below {w : ClockSpace}
    (hw : DetStructures.Path.Clock.GoodClock w) (M : ℝ) :
    Set.Finite {n : ℕ | DetStructures.Path.Clock.epoch w (n + 1) ≤ M} := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hw.2) (M + 1)
  apply (Set.finite_lt_nat N).subset
  intro n hn
  by_contra h
  change ¬ n < N at h
  have hbound := hN (n + 1) (by omega)
  change DetStructures.Path.Clock.epoch w (n + 1) ≤ M at hn
  linarith

theorem finite_half_arrows (R : Rates) (ω : Sample) (x : ℤ)
    (dir : Direction) (future : Bool) (a b : ℝ) :
    Set.Finite {t | a ≤ t ∧ t ≤ b ∧
      ∃ n, arrowTime R ω x dir future n = some t} := by
  by_cases h : 0 < channelRate R x dir ∧
      DetStructures.Path.Clock.GoodClock (ω (x, dir, future))
  · cases future with
    | false =>
      apply ((finite_epoch_indices_below h.2 (-a)).image
        (fun n => -DetStructures.Path.Clock.epoch (ω (x, dir, false)) (n + 1))).subset
      rintro t ⟨hat, _, n, hn⟩
      simp only [arrowTime, h, ↓reduceIte, Bool.false_eq_true] at hn
      obtain rfl := Option.some.inj hn
      exact ⟨n, by simpa using (neg_le_neg hat), rfl⟩
    | true =>
      apply ((finite_epoch_indices_below h.2 b).image
        (fun n => DetStructures.Path.Clock.epoch (ω (x, dir, true)) (n + 1))).subset
      rintro t ⟨_, htb, n, hn⟩
      simp only [arrowTime, h, ↓reduceIte] at hn
      obtain rfl := Option.some.inj hn
      exact ⟨n, htb, rfl⟩
  · simp [arrowTime, h]

/-- Each channel has finitely many arrows in every bounded time interval,
even on exceptional samples, where unusable clocks were erased. -/
theorem locallyFinite (R : Rates) (ω : Sample) : LocallyFinite R ω := by
  intro x dir a b
  apply ((finite_half_arrows R ω x dir false a b).union
    (finite_half_arrows R ω x dir true a b)).subset
  rintro t ⟨ha, hb, future, n, hn⟩
  cases future
  · exact Or.inl ⟨ha, hb, n, hn⟩
  · exact Or.inr ⟨ha, hb, n, hn⟩

theorem measurableSet_arrowTime_eq (R : Rates) (x : ℤ) (dir : Direction)
    (future : Bool) (n : ℕ) (t : ℝ) :
    MeasurableSet {ω : Sample | arrowTime R ω x dir future n = some t} := by
  by_cases hr : 0 < channelRate R x dir
  · have hg : MeasurableSet {ω : Sample |
        DetStructures.Path.Clock.GoodClock (ω (x, dir, future))} :=
      DetStructures.Path.Clock.measurableSet_goodClock.preimage (measurable_pi_apply _)
    have he : Measurable (fun ω : Sample =>
        if future then DetStructures.Path.Clock.epoch (ω (x, dir, future)) (n + 1)
        else -DetStructures.Path.Clock.epoch (ω (x, dir, future)) (n + 1)) := by
      cases future
      · exact ((DetStructures.Path.Clock.measurable_epoch _).comp
          (measurable_pi_apply _)).neg
      · exact (DetStructures.Path.Clock.measurable_epoch _).comp (measurable_pi_apply _)
    convert hg.inter (measurableSet_eq_fun he (measurable_const (a := t))) using 1
    ext ω
    simp [arrowTime, hr]
  · simp [arrowTime, hr]

theorem measurableSet_arrowAt (R : Rates) (x : ℤ) (dir : Direction) (t : ℝ) :
    MeasurableSet {ω : Sample | ArrowAt R ω x dir t} := by
  simp only [ArrowAt, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun future => MeasurableSet.iUnion fun n =>
    measurableSet_arrowTime_eq R x dir future n t

theorem epoch_pos {w : ClockSpace} (hw : DetStructures.Path.Clock.GoodClock w)
    (n : ℕ) : 0 < DetStructures.Path.Clock.epoch w (n + 1) := by
  simpa only [DetStructures.Path.Clock.epoch_zero] using
    DetStructures.Path.Clock.strictMono_epoch hw.1 (Nat.zero_lt_succ n)

theorem no_arrow_at_zero (R : Rates) (ω : Sample) (x : ℤ) (dir : Direction) :
    ¬ ArrowAt R ω x dir 0 := by
  rintro ⟨future, n, hn⟩
  by_cases h : 0 < channelRate R x dir ∧
      DetStructures.Path.Clock.GoodClock (ω (x, dir, future))
  · have hp := epoch_pos h.2 n
    simp only [arrowTime, ite_eq_left h, Option.some.injEq] at hn
    cases future <;> simp only [Bool.false_eq_true, ↓reduceIte] at hn <;> linarith
  · simp [arrowTime, h] at hn

end KM.Graphical
