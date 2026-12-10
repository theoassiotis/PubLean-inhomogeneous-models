module

public import KM.Graphical.IsolatedJumpLaw
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Uniform local graphical transition bounds and actual adjacent derivatives.
All probabilities refer to the constructed arrow-flow law. The quadratic
bounds follow from isolated events, crossing barriers and a three-event
probability partition, with no generator or birth--death law hypothesis. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators
namespace KM.Graphical.LocalJumpDerivative
open DetStructures.Path.Clock LocalJumpLaw IsolatedJumpLaw InfiniteFlow FiniteFlow ClockIncrements

/-- A closed upward boundary traps the actual infinite graphical path from
any starting site on its left. The opposite boundary comes from actual barriers. -/
theorem flow_le_of_zero_right {R : Rates} {ω : Sample} (hg : Good R ω)
    (t : ℝ) (x b : ℤ) (hxb : x ≤ b) (hc : channelCount R t (b,.right) ω = 0) :
    flow R 0 t x ω ≤ b := by
  obtain ⟨l,r,hlx,hbr,hl,hr⟩ := hg.2 (|t|) x b
  have hx : x ∈ Icc l b := ⟨hlx.le,hxb⟩
  have hleft : ∀ v, 0 < v → v ≤ t → ¬ ArrowAt R ω l .left v := by
    intro v hv hvt
    apply hl v
    rw [abs_of_pos hv]
    exact hvt.trans (le_abs_self t)
  have hright : ∀ v, 0 < v → v ≤ t → ¬ ArrowAt R ω b .right v :=
    fun v hv hvt => zero_count_no_arrow R t (b,.right) ω hc v hv hvt
  rw [flow_eq_finite_interval hg.1 hx hleft hright]
  exact (finite_mem_Icc hg.1 _ hx hleft hright).2

/-- The corresponding closed downward boundary traps paths started on its right. -/
theorem flow_ge_of_zero_left {R : Rates} {ω : Sample} (hg : Good R ω)
    (t : ℝ) (x b : ℤ) (hbx : b ≤ x) (hc : channelCount R t (b,.left) ω = 0) :
    b ≤ flow R 0 t x ω := by
  obtain ⟨l,r,hlb,hxr,hl,hr⟩ := hg.2 (|t|) b x
  have hx : x ∈ Icc b r := ⟨hbx,hxr.le⟩
  have hleft : ∀ v, 0 < v → v ≤ t → ¬ ArrowAt R ω b .left v :=
    fun v hv hvt => zero_count_no_arrow R t (b,.left) ω hc v hv hvt
  have hright : ∀ v, 0 < v → v ≤ t → ¬ ArrowAt R ω r .right v := by
    intro v hv hvt
    apply hr v
    rw [abs_of_pos hv]
    exact hvt.trans (le_abs_self t)
  rw [flow_eq_finite_interval hg.1 hx hleft hright]
  exact (finite_mem_Icc hg.1 _ hx hleft hright).1

/-- Every actual nearest-neighbor jump must cross its departure channel. -/
theorem jump_implies_positive_count {R : Rates} {ω : Sample} (hg : Good R ω)
    (t : ℝ) (x : ℤ) (dir : KM.Direction)
    (hj : flow R 0 t x ω = destination x dir) :
    channelCount R t (x,dir) ω ≠ 0 := by
  intro hz
  cases dir with
  | right =>
    have h := flow_le_of_zero_right hg t x x le_rfl hz
    simp only [destination] at hj
    omega
  | left =>
    have h := flow_ge_of_zero_left hg t x x le_rfl hz
    simp only [destination] at hj
    omega

/-- Exact no-arrow count probability for one actual channel. -/
theorem channel_zero_mass (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t) (c : Channel) :
    law E.rates {ω | channelCount E.rates t c ω = 0} =
      ENNReal.ofReal (Real.exp (-channelRate E.rates c.1 c.2*t)) := by
  have h := finite_channelCount_mass E.rates t ht {c} (fun _ => 0)
    (fun c _ => channelRate_nonneg E c.1 c.2)
  simpa [mass] using h

/-- The actual jump probability is bounded above by the probability that
its necessary departure channel rings at least once. -/
theorem flow_jump_upper_bound_real (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (x : ℤ) (dir : KM.Direction) :
    (law E.rates).real {ω | flow E.rates 0 t x ω = destination x dir} ≤
      1-Real.exp (-channelRate E.rates x dir*t) := by
  have hs : ∀ᵐ ω ∂law E.rates, flow E.rates 0 t x ω = destination x dir →
      channelCount E.rates t (x,dir) ω ≠ 0 := by
    filter_upwards [ae_good E] with ω hg hj
    exact jump_implies_positive_count hg t x dir hj
  have hm := ENNReal.toReal_mono (measure_ne_top (law E.rates) _) (measure_mono_ae hs)
  change (law E.rates).real {ω | flow E.rates 0 t x ω = destination x dir} ≤
    (law E.rates).real {ω | channelCount E.rates t (x,dir) ω ≠ 0} at hm
  have hc := probReal_add_probReal_compl (μ := law E.rates)
    (measurableSet_eq_fun (channelCount_measurable E.rates t (x,dir)) (measurable_const (a := 0)))
  change (law E.rates).real {ω | channelCount E.rates t (x,dir) ω = 0} +
    (law E.rates).real {ω | channelCount E.rates t (x,dir) ω ≠ 0} = 1 at hc
  have hz : (law E.rates).real {ω | channelCount E.rates t (x,dir) ω = 0} =
      Real.exp (-channelRate E.rates x dir*t) := by
    rw [measureReal_def, channel_zero_mass E t ht (x,dir), ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [hz] at hc
  linarith


private theorem one_sub_exp_neg_le (a : ℝ) : 1-Real.exp (-a) ≤ a := by
  linarith [Real.add_one_le_exp (-a)]

/-- An actual adjacent transition cannot exceed its first-order departure rate. -/
theorem flow_jump_le_rate_mul_time (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (x : ℤ) (dir : KM.Direction) :
    (law E.rates).real {ω | flow E.rates 0 t x ω = destination x dir} ≤
      channelRate E.rates x dir * t :=
  (flow_jump_upper_bound_real E t ht x dir).trans (by
    simpa only [neg_mul] using one_sub_exp_neg_le (channelRate E.rates x dir*t))

/-- Quantitative actual adjacent-entry error against the literal local rate. -/
theorem flow_jump_error_bound (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (x : ℤ) (dir : KM.Direction) :
    |(law E.rates).real {ω | flow E.rates 0 t x ω = destination x dir} -
      channelRate E.rates x dir*t| ≤
        channelRate E.rates x dir *
          (exitRate E.rates x + exitRate E.rates (destination x dir))*t^2 := by
  have hu := flow_jump_le_rate_mul_time E t ht x dir
  have hl := flow_jump_lower_bound_real E t ht x dir
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  calc
    _ ≤ channelRate E.rates x dir*t *
        (1-Real.exp (-(exitRate E.rates x + exitRate E.rates (destination x dir))*t)) := by linarith
    _ ≤ channelRate E.rates x dir*t *
        ((exitRate E.rates x + exitRate E.rates (destination x dir))*t) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (channelRate_nonneg E x dir) ht)
      simpa only [neg_mul] using one_sub_exp_neg_le
        ((exitRate E.rates x + exitRate E.rates (destination x dir))*t)
    _ = _ := by ring

/-- A uniform quadratic bound from the actual global clock bound. -/
theorem flow_jump_error_uniform (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (x : ℤ) (dir : KM.Direction) :
    |(law E.rates).real {ω | flow E.rates 0 t x ω = destination x dir} -
      channelRate E.rates x dir*t| ≤ 4*E.clock^2*t^2 := by
  apply (flow_jump_error_bound E t ht x dir).trans
  have hr := bounded_channelRate_le E x dir
  have hC : exitRate E.rates x + exitRate E.rates (destination x dir) ≤ 4*E.clock := by
    unfold exitRate
    linarith [bounded_channelRate_le E x .right, bounded_channelRate_le E x .left,
      bounded_channelRate_le E (destination x dir) .right,
      bounded_channelRate_le E (destination x dir) .left]
  have hC0 : 0 ≤ exitRate E.rates x + exitRate E.rates (destination x dir) := by
    exact add_nonneg
      (add_nonneg (channelRate_nonneg E x .right) (channelRate_nonneg E x .left))
      (add_nonneg (channelRate_nonneg E (destination x dir) .right)
        (channelRate_nonneg E (destination x dir) .left))
  have hm := mul_le_mul hr hC hC0 E.clock_pos.le
  calc
    _ ≤ (E.clock*(4*E.clock))*t^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    _ = _ := by ring

/-- Channel-rate version of the no-jump estimate, valid for all integer rows,
including the erased negative rows of the half-line construction. -/
theorem flow_stay_lower_bound_channels_real (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (x : ℤ) :
    Real.exp (-exitRate E.rates x*t) ≤ (law E.rates).real {ω | flow E.rates 0 t x ω = x} := by
  have hs : ∀ᵐ ω ∂law E.rates, QuietAt E.rates t x ω → flow E.rates 0 t x ω = x := by
    filter_upwards [ae_noSimultaneous E.rates] with ω hω hq
    exact flow_eq_self_of_noOutgoing hω (quietAt_noOutgoing hq)
  have h := ENNReal.toReal_mono (measure_ne_top (law E.rates) _) (measure_mono_ae hs)
  change (law E.rates).real {ω | QuietAt E.rates t x ω} ≤
    (law E.rates).real {ω | flow E.rates 0 t x ω = x} at h
  rw [measureReal_def, quietAt_mass E t ht x, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
  exact h

/-- The three local endpoint fibers and their complement partition probability. -/
theorem flow_local_partition (E : BoundedPaths.Environment) (t : ℝ) (x : ℤ) :
    (law E.rates).real {ω | flow E.rates 0 t x ω = x} +
    (law E.rates).real {ω | flow E.rates 0 t x ω = x+1} +
    (law E.rates).real {ω | flow E.rates 0 t x ω = x-1} +
    (law E.rates).real {ω | flow E.rates 0 t x ω ≠ x ∧
      flow E.rates 0 t x ω ≠ x+1 ∧ flow E.rates 0 t x ω ≠ x-1} = 1 := by
  let A : Set Sample := {ω | flow E.rates 0 t x ω = x}
  let B : Set Sample := {ω | flow E.rates 0 t x ω = x+1}
  let C : Set Sample := {ω | flow E.rates 0 t x ω = x-1}
  have hm (y : ℤ) : MeasurableSet {ω | flow E.rates 0 t x ω = y} :=
    measurableSet_eq_fun (flow_measurable E.rates 0 t x) measurable_const
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro ω ha hb
    change flow E.rates 0 t x ω = x at ha
    change flow E.rates 0 t x ω = x+1 at hb
    omega
  have hABC : Disjoint (A ∪ B) C := by
    apply Set.disjoint_left.mpr
    intro ω hab hc
    change flow E.rates 0 t x ω = x-1 at hc
    rcases hab with ha | hb
    · change flow E.rates 0 t x ω = x at ha
      omega
    · change flow E.rates 0 t x ω = x+1 at hb
      omega
  have h := probReal_add_probReal_compl (μ := law E.rates) (((hm x).union (hm (x+1))).union (hm (x-1)))
  have he : ((A ∪ B) ∪ C)ᶜ = {ω | flow E.rates 0 t x ω ≠ x ∧
      flow E.rates 0 t x ω ≠ x+1 ∧ flow E.rates 0 t x ω ≠ x-1} := by
    ext ω
    simp [A, B, C, and_assoc]
  rw [he, measureReal_union hABC (hm (x-1)), measureReal_union hAB (hm (x+1))] at h
  exact h

/-- Uniform quadratic probability of ending outside the nearest-neighbor
row. It follows from actual local jump bounds and total probability. -/
theorem flow_outside_error_uniform (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t) (x : ℤ) :
    (law E.rates).real {ω | flow E.rates 0 t x ω ≠ x ∧
      flow E.rates 0 t x ω ≠ x+1 ∧ flow E.rates 0 t x ω ≠ x-1} ≤ 8*E.clock^2*t^2 := by
  have hs := flow_stay_lower_bound_channels_real E t ht x
  have hexp : 1-Real.exp (-exitRate E.rates x*t) ≤ exitRate E.rates x*t := by
    simpa only [neg_mul] using one_sub_exp_neg_le (exitRate E.rates x*t)
  have hr := (abs_le.mp (flow_jump_error_uniform E t ht x .right)).1
  have hl := (abs_le.mp (flow_jump_error_uniform E t ht x .left)).1
  simp only [destination] at hr hl
  have hp := flow_local_partition E t x
  unfold exitRate at hs hexp
  nlinarith


/-- The actual right-time adjacent graphical derivative equals its literal
channel rate. This follows from the proved uniform quadratic error. -/
theorem flow_jump_derivative (E : BoundedPaths.Environment) (x : ℤ) (dir : KM.Direction) :
    Tendsto (fun t : ℝ => (law E.rates).real
      {ω | flow E.rates 0 t x ω = destination x dir} / t)
        (nhdsWithin 0 (Ioi 0)) (nhds (channelRate E.rates x dir)) := by
  let r := channelRate E.rates x dir
  have hlo : Tendsto (fun t : ℝ => r-4*E.clock^2*t) (nhdsWithin 0 (Ioi 0)) (nhds r) := by
    have hc : Continuous (fun t : ℝ => r-4*E.clock^2*t) := by fun_prop
    have hh : Tendsto (fun t : ℝ => r-4*E.clock^2*t) (nhds (0 : ℝ))
        (nhds (r-4*E.clock^2*0)) := hc.continuousAt.tendsto
    simpa only [mul_zero, sub_zero] using hh.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hhi : Tendsto (fun t : ℝ => r+4*E.clock^2*t) (nhdsWithin 0 (Ioi 0)) (nhds r) := by
    have hc : Continuous (fun t : ℝ => r+4*E.clock^2*t) := by fun_prop
    have hh : Tendsto (fun t : ℝ => r+4*E.clock^2*t) (nhds (0 : ℝ))
        (nhds (r+4*E.clock^2*0)) := hc.continuousAt.tendsto
    simpa only [mul_zero, add_zero] using hh.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0 < t := ht
    apply (le_div_iff₀ ht).mpr
    have h := (abs_le.mp (flow_jump_error_uniform E t ht.le x dir)).1
    dsimp [r]
    nlinarith
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0 < t := ht
    apply (div_le_iff₀ ht).mpr
    have h := (abs_le.mp (flow_jump_error_uniform E t ht.le x dir)).2
    dsimp [r]
    nlinarith

/-- Original live right-jump graphical derivative, including x=0. -/
theorem flow_right_derivative (E : BoundedPaths.Environment) (x : ℤ) (hx : 0 ≤ x) :
    Tendsto (fun t : ℝ => (law E.rates).real {ω | flow E.rates 0 t x ω = x+1} / t)
      (nhdsWithin 0 (Ioi 0)) (nhds (E.rates.birth x)) := by
  simpa only [destination, channelRate, show InLattice E.rates.lattice x from Or.inr hx,
    ite_true] using flow_jump_derivative E x .right

/-- Original live left-jump derivative; at the reflecting wall the value is zero. -/
theorem flow_left_derivative (E : BoundedPaths.Environment) (x : ℤ) (hx : 0 ≤ x) :
    Tendsto (fun t : ℝ => (law E.rates).real {ω | flow E.rates 0 t x ω = x-1} / t)
      (nhdsWithin 0 (Ioi 0)) (nhds (E.rates.death x)) := by
  simpa only [destination, channelRate, show InLattice E.rates.lattice x from Or.inr hx,
    ite_true] using flow_jump_derivative E x .left

end KM.Graphical.LocalJumpDerivative
