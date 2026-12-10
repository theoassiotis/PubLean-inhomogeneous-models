module

public import KM.Graphical.InfiniteFlow
public import KM.Graphical.ClockIncrements

/-! Local event bounds for the actual site-arrow flow of §2.2. The count
variables erase nonpositive-rate auxiliary clocks exactly as `arrowTime`
does. No graphical generator or birth--death identification is assumed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators
namespace KM.Graphical.LocalJumpLaw
open DetStructures.Path.Clock ClockIncrements InfiniteFlow FiniteFlow FiniteArrows

abbrev Channel := ℤ × KM.Direction

/-- Count of the active positive-time channel; erased auxiliary channels
have count zero, independently of their sampled positive auxiliary rate. -/
def clockCount (R : Rates) (t : ℝ) (c : Channel) (w : ClockSpace) : ℕ :=
  if 0 < channelRate R c.1 c.2 then count t w else 0

def channelCount (R : Rates) (t : ℝ) (c : Channel) (ω : Sample) : ℕ :=
  clockCount R t c (ω (c.1,c.2,true))

theorem clockCount_measurable (R : Rates) (t : ℝ) (c : Channel) :
    Measurable (clockCount R t c) := by
  unfold clockCount
  split_ifs
  · exact measurable_count t
  · exact measurable_const

theorem channelCount_measurable (R : Rates) (t : ℝ) (c : Channel) :
    Measurable (channelCount R t c) :=
  (clockCount_measurable R t c).comp (measurable_pi_apply _)

/-- The actual channel rates are nonnegative, including empty off-lattice
channels and the reflecting-wall death channel. -/
theorem channelRate_nonneg (E : BoundedPaths.Environment) (x : ℤ) (dir : KM.Direction) :
    0 ≤ channelRate E.rates x dir := by
  by_cases hx : InLattice E.rates.lattice x
  · cases dir with
    | right => simpa [channelRate, hx] using (E.positive.1 x hx).le
    | left =>
      by_cases he : x = 0
      · subst x
        simp [channelRate, hx, E.positive.2.2 E.halfLine]
      · simpa [channelRate, hx] using (E.positive.2.1 x hx (Or.inr he)).le
  · simp [channelRate, hx]

/-- Exact marginal active count law, with zero-rate channels treated literally. -/
theorem clockCount_mass (R : Rates) (t : ℝ) (ht : 0 ≤ t) (c : Channel)
    (hc : 0 ≤ channelRate R c.1 c.2) (n : ℕ) :
    clockLaw R (c.1,c.2,true) {w | clockCount R t c w = n} =
      mass (channelRate R c.1 c.2) t n := by
  by_cases hp : 0 < channelRate R c.1 c.2
  · simp only [clockLaw, clockCount, hp, ite_true, samplingRate]
    exact measure_count hp n ht
  · have hz : channelRate R c.1 c.2 = 0 := by linarith
    cases n <;> simp [clockCount, hz, mass]

/-- Exact joint masses for any finite set of actual active channels. -/
theorem finite_channelCount_mass (R : Rates) (t : ℝ) (ht : 0 ≤ t)
    (S : Finset Channel) (n : Channel → ℕ)
    (hS : ∀ c ∈ S, 0 ≤ channelRate R c.1 c.2) :
    law R {ω | ∀ c ∈ S, channelCount R t c ω = n c} =
      ∏ c ∈ S, mass (channelRate R c.1 c.2) t (n c) := by
  have hinj : Function.Injective (fun c : Channel => (c.1,c.2,true)) := by
    intro c d h
    exact Prod.ext (congrArg (fun k : Index => k.1) h) (congrArg (fun k : Index => k.2.1) h)
  have h := ((independent_clocks R).precomp hinj).measure_inter_preimage_eq_mul S
    (sets := fun c => {w : ClockSpace | clockCount R t c w = n c})
    (fun c _ => measurableSet_eq_fun (clockCount_measurable R t c) measurable_const)
  have he : (⋂ c ∈ S, (fun ω : Sample => ω (c.1,c.2,true)) ⁻¹'
      {w : ClockSpace | clockCount R t c w = n c}) =
        {ω | ∀ c ∈ S, channelCount R t c ω = n c} := by
    ext ω
    simp [channelCount]
  rw [← he, h]
  apply Finset.prod_congr rfl
  intro c hc
  rw [← Measure.map_apply (measurable_pi_apply (c.1,c.2,true))
    (measurableSet_eq_fun (clockCount_measurable R t c) measurable_const), map_clock]
  exact clockCount_mass R t ht c (hS c hc) (n c)

/-- An active count of zero excludes every actual arrow in the positive
window, including when other sampled clocks are exceptional. -/
theorem zero_count_no_arrow (R : Rates) (t : ℝ) (c : Channel) (ω : Sample)
    (hc : channelCount R t c ω = 0) (v : ℝ) (hv : 0 < v) (hvt : v ≤ t) :
    ¬ ArrowAt R ω c.1 c.2 v := by
  rintro ⟨b,n,hn⟩
  have hg : 0 < channelRate R c.1 c.2 ∧ GoodClock (ω (c.1,c.2,b)) := by
    by_contra h
    simp [arrowTime, h] at hn
  have he := arrowTime_some_signedEpoch hn
  cases b with
  | false =>
    have hp := Graphical.epoch_pos hg.2 n
    simp only [signedEpoch, Bool.false_eq_true, ite_false] at he
    linarith
  | true =>
    have hcount : count t (ω (c.1,c.2,true)) = 0 := by
      simpa only [channelCount, clockCount, hg.1, ite_true] using hc
    have hupper := count_upper hg.2 t
    rw [hcount] at hupper
    have hmono := (strictMono_epoch hg.2.1).monotone (show 1 ≤ n+1 by omega)
    simp only [signedEpoch, ite_true] at he
    linarith

/-- No outgoing actual arrows at one site throughout the observation window. -/
def NoOutgoing (R : Rates) (t : ℝ) (x : ℤ) (ω : Sample) : Prop :=
  ∀ dir v, 0 < v → v ≤ t → ¬ ArrowAt R ω x dir v

/-- The graphical path cannot move if neither outgoing channel rings. -/
theorem flow_eq_self_of_noOutgoing {R : Rates} {t : ℝ} {x : ℤ} {ω : Sample}
    (hω : NoSimultaneous R ω) (hquiet : NoOutgoing R t x ω) :
    flow R 0 t x ω = x := by
  rw [flow_eq_finite_interval hω (show x ∈ Icc x x by simp)
    (fun v hv hvt => hquiet .left v hv hvt) (fun v hv hvt => hquiet .right v hv hvt),
    finite_eq_run hω]
  have he : siteEvents R (Finset.Icc x x) 0 t ω = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨hs,hv,hvt,har⟩ := (mem_siteEvents_iff R _ 0 t ω a).mp ha
    have hsite : a.2.site = x := by simpa using hs
    exact hquiet a.2.direction a.1 hv hvt (by simpa only [hsite] using har)
  rw [he]
  rfl

/-- Both outgoing active counts are zero. -/
def QuietAt (R : Rates) (t : ℝ) (x : ℤ) (ω : Sample) : Prop :=
  channelCount R t (x,.right) ω = 0 ∧ channelCount R t (x,.left) ω = 0

theorem quietAt_noOutgoing {R : Rates} {t : ℝ} {x : ℤ} {ω : Sample}
    (hq : QuietAt R t x ω) : NoOutgoing R t x ω := by
  intro dir v hv hvt
  cases dir
  · exact zero_count_no_arrow R t (x,.right) ω hq.1 v hv hvt
  · exact zero_count_no_arrow R t (x,.left) ω hq.2 v hv hvt


/-- The exact quiet-site probability uses actual rates, so an erased wall
channel contributes exp(0)=1 rather than an auxiliary sampling-rate factor. -/
theorem quietAt_mass (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t) (x : ℤ) :
    law E.rates {ω | QuietAt E.rates t x ω} =
      ENNReal.ofReal (Real.exp (-(channelRate E.rates x .right +
        channelRate E.rates x .left)*t)) := by
  have h := finite_channelCount_mass E.rates t ht {(x,.right),(x,.left)} (fun _ => 0)
    (fun c _ => channelRate_nonneg E c.1 c.2)
  have hm : law E.rates {ω | QuietAt E.rates t x ω} =
      mass (channelRate E.rates x .right) t 0 * mass (channelRate E.rates x .left) t 0 := by
    simpa [QuietAt] using h
  rw [hm]
  simp only [mass, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

/-- A concrete no-jump lower bound for the actual infinite graphical flow. -/
theorem flow_stay_lower_bound (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (x : ℤ) (hx : 0 ≤ x) :
    ENNReal.ofReal (Real.exp (-(E.rates.birth x + E.rates.death x)*t)) ≤
      law E.rates {ω | flow E.rates 0 t x ω = x} := by
  have hs : ∀ᵐ ω ∂law E.rates, QuietAt E.rates t x ω → flow E.rates 0 t x ω = x := by
    filter_upwards [ae_noSimultaneous E.rates] with ω hω hq
    exact flow_eq_self_of_noOutgoing hω (quietAt_noOutgoing hq)
  have h := measure_mono_ae hs
  change law E.rates {ω | QuietAt E.rates t x ω} ≤
    law E.rates {ω | flow E.rates 0 t x ω = x} at h
  rw [quietAt_mass E t ht x] at h
  have hlive : InLattice E.rates.lattice x := Or.inr hx
  simpa only [channelRate, hlive, ite_true] using h

/-- Real probability form of the actual no-jump lower bound. -/
theorem flow_stay_lower_bound_real (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (x : ℤ) (hx : 0 ≤ x) :
    Real.exp (-(E.rates.birth x + E.rates.death x)*t) ≤
      (law E.rates).real {ω | flow E.rates 0 t x ω = x} := by
  have h := ENNReal.toReal_mono (measure_ne_top (law E.rates) _)
    (flow_stay_lower_bound E t ht x hx)
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, measureReal_def] using h

/-- The reflecting wall has no downward-rate penalty. -/
theorem wall_stay_lower_bound (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (Real.exp (-E.rates.birth 0*t)) ≤
      law E.rates {ω | flow E.rates 0 t 0 ω = 0} := by
  simpa only [E.positive.2.2 E.halfLine, add_zero] using flow_stay_lower_bound E t ht 0 le_rfl

end KM.Graphical.LocalJumpLaw
