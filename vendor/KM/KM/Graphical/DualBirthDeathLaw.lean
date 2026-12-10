module

public import KM.Graphical.PoissonSkeleton
public import KM.Graphical.SiegmundFlow
public import KM.Graphical.BirthDeathIdentification
public import KM.FiniteBoxComparison
public import KM.BoundedDuality

/-! Fixed-time law of the actual inverse-cut graphical dual, including the
absorbing cemetery -1. The killed bounded process is embedded literally;
no reflecting environment is introduced for the dual rates. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace KM.Graphical.DualBirthDeathLaw
open SiegmundFlow PoissonSkeleton

/-- Endpoint law of the actual bounded process, with none mapped to -1. -/
def endpointLaw (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ) (y : ℕ) : Measure ℤ :=
  (BoundedPaths.pathLaw E dual (some y)).map
    (fun ω => embed (BoundedPaths.process t ω))

instance endpointLaw_probability (E : BoundedPaths.Environment) (dual : Bool) (t : ℝ) (y : ℕ) :
    IsProbabilityMeasure (endpointLaw E dual t y) := by
  unfold endpointLaw
  infer_instance

theorem embed_measurable : Measurable embed := measurable_of_countable _

theorem embedded_process_measurable (t : ℝ) :
    Measurable (fun ω => embed (BoundedPaths.process t ω)) :=
  embed_measurable.comp (BoundedPaths.process_measurable t)

theorem endpointLaw_live_singleton (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (y m : ℕ) :
    endpointLaw E dual t y {(m : ℤ)} =
      ENNReal.ofReal (BoundedPaths.kernel E dual t (some y) (some m)) := by
  rw [endpointLaw, Measure.map_apply (embedded_process_measurable t) (measurableSet_singleton _)]
  have he : (fun ω => embed (BoundedPaths.process t ω)) ⁻¹' {(m : ℤ)} =
      {ω | BoundedPaths.process t ω = some m} := by
    ext ω
    change embed (BoundedPaths.process t ω) = embed (some m) ↔ _
    exact embed_injective.eq_iff
  rw [he]
  exact BoundedDuality.pathLaw_singleton E dual t ht (some y) (some m)

/-- The embedded original lower CDF excludes its probability-zero dead state. -/
theorem original_endpoint_Iic (E : BoundedPaths.Environment) (t : ℝ) (x y : ℕ) :
    endpointLaw E false t x (Iic (y : ℤ)) =
      BoundedPaths.pathLaw E false (some x) (BoundedDuality.LowerEvent t y) := by
  rw [endpointLaw, Measure.map_apply (embedded_process_measurable t) measurableSet_Iic]
  apply measure_congr
  filter_upwards [BoundedPaths.pathLaw_original_ae_live E x] with ω hω
  apply propext
  cases he : BoundedPaths.process t ω with
  | none => exact (hω t he).elim
  | some k => simp [BoundedDuality.LowerEvent, he, embed]

/-- The killed dual upper tail contains only live endpoints, including at cutoff zero. -/
theorem dual_endpoint_Ici (E : BoundedPaths.Environment) (t : ℝ) (y x : ℕ) :
    endpointLaw E true t y (Ici (x : ℤ)) =
      BoundedPaths.pathLaw E true (some y) (BoundedDuality.UpperEvent t x) := by
  rw [endpointLaw, Measure.map_apply (embedded_process_measurable t) measurableSet_Ici]
  congr 1
  ext ω
  cases he : BoundedPaths.process t ω with
  | none => simp [BoundedDuality.UpperEvent, he, embed]; omega
  | some k => simp [BoundedDuality.UpperEvent, he, embed]

/-- All embedded bounded endpoints lie at or above the cemetery. -/
theorem endpointLaw_Ici_below (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (y : ℕ) (x : ℤ) (hx : x ≤ -1) :
    endpointLaw E dual t y (Ici x) = 1 := by
  rw [endpointLaw, Measure.map_apply (embedded_process_measurable t) measurableSet_Ici]
  have he : (fun ω => embed (BoundedPaths.process t ω)) ⁻¹' Ici x = Set.univ := by
    ext ω
    simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
    cases BoundedPaths.process t ω <;> simp only [embed] <;> omega
  rw [he, measure_univ]

/-- The actual inverse-cut graphical dual has the same cemetery support. -/
theorem dualTransition_Ici_below (E : BoundedPaths.Environment) (t : ℝ) (y : ℕ)
    (x : ℤ) (hx : x ≤ -1) : dualTransition E.rates 0 t y (Ici x) = 1 := by
  rw [dualTransition, Measure.map_apply (DualInfiniteFlow.dualFlow_measurable E.rates 0 t y)
    measurableSet_Ici]
  have he : DualInfiniteFlow.dualFlow E.rates 0 t (y : ℤ) ⁻¹' Ici x = Set.univ := by
    ext ω
    simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
    exact hx.trans (DualInfiniteFlow.dualFlow_ge_cemetery E
      (show (-1 : ℤ) ≤ y by omega) 0 t ω)
  rw [he, measure_univ]

theorem original_transition_eq_endpointLaw (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t)
    (x : ℕ) :
    SiegmundFlow.transition E.rates 0 t x = endpointLaw E false t x := by
  apply Measure.ext_of_singleton
  intro z
  by_cases hz : 0 ≤ z
  · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hz
    rw [endpointLaw_live_singleton E false t ht x m, ← BirthDeathIdentification.kernel_eq_boundedPaths E t ht x m]
    exact (ENNReal.ofReal_toReal (measure_ne_top (SiegmundFlow.transition E.rates 0 t x) {(m : ℤ)})).symm
  · have hg : SiegmundFlow.transition E.rates 0 t (x : ℤ) {z} = 0 := by
      apply measure_mono_null (t := Iio 0) (fun _ h => by simpa only [Set.mem_singleton_iff] using h ▸ lt_of_not_ge hz)
      exact transition_no_negative E 0 t (Int.natCast_nonneg x)
    rw [hg]
    symm
    rw [endpointLaw, Measure.map_apply (embedded_process_measurable t) (measurableSet_singleton z)]
    trans (BoundedPaths.pathLaw E false (some x)) ∅
    · apply measure_congr
      filter_upwards [BoundedPaths.pathLaw_original_ae_live E x] with ω hω
      apply propext
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro hembed
      cases he : BoundedPaths.process t ω with
      | none => exact hω t he
      | some k => simp only [he, embed] at hembed; omega
    · exact measure_empty

/-- The actual inverse-cut graphical dual law is exactly the actual killed
bounded birth--death endpoint law, including its cemetery atom. -/
theorem dualTransition_eq_endpointLaw (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t)
    (y : ℕ) :
    dualTransition E.rates 0 t y = endpointLaw E true t y := by
  apply Measure.ext_of_Ici
  intro x
  by_cases hx : 0 ≤ x
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hx
    rw [← pathwise_probability_duality E 0 t n y,
      original_transition_eq_endpointLaw E t ht n, original_endpoint_Iic,
      dual_endpoint_Ici]
    exact BoundedDuality.pathLaw_lower_eq_dual_upper E t ht n y
  · have hx' : x ≤ -1 := by omega
    rw [dualTransition_Ici_below E t y x hx', endpointLaw_Ici_below E true t y x hx']


/-- The embedded cemetery atom is the killed process's actual none atom. -/
theorem endpointLaw_cemetery_singleton (E : BoundedPaths.Environment) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (y : ℕ) :
    endpointLaw E dual t y {-1} =
      ENNReal.ofReal (BoundedPaths.kernel E dual t (some y) none) := by
  rw [endpointLaw, Measure.map_apply (embedded_process_measurable t) (measurableSet_singleton _)]
  have he : (fun ω => embed (BoundedPaths.process t ω)) ⁻¹' {(-1 : ℤ)} =
      {ω | BoundedPaths.process t ω = none} := by
    ext ω
    change embed (BoundedPaths.process t ω) = embed none ↔ _
    exact embed_injective.eq_iff
  rw [he]
  exact BoundedDuality.pathLaw_singleton E dual t ht (some y) none

/-- Both constructions absorb at the same literal cemetery coordinate. -/
theorem dualTransition_cemetery_eq_embedded (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t) :
    dualTransition E.rates 0 t (-1) =
      (BoundedPaths.pathLaw E true none).map (fun ω => embed (BoundedPaths.process t ω)) := by
  rw [SiegmundFlow.dualTransition_cemetery E 0 t]
  have he : (fun ω => embed (BoundedPaths.process t ω)) =ᵐ[BoundedPaths.pathLaw E true none]
      (fun _ => (-1 : ℤ)) := by
    filter_upwards [BoundedPaths.pathLaw_ae_start E true none,
      BoundedPaths.pathLaw_ae_absorbing E true none] with ω hstart habs
    rw [habs 0 t le_rfl ht hstart]
    rfl
  rw [Measure.map_congr he, Measure.map_const, measure_univ, one_smul]

/-- The actual graphical dual assigns no mass strictly below its cemetery. -/
theorem dualTransition_singleton_below_cemetery (E : BoundedPaths.Environment)
    (t : ℝ) (y : ℕ) (z : ℤ) (hz : z < -1) :
    dualTransition E.rates 0 t y {z} = 0 := by
  rw [dualTransition, Measure.map_apply (DualInfiniteFlow.dualFlow_measurable E.rates 0 t y)
    (measurableSet_singleton z)]
  have he : DualInfiniteFlow.dualFlow E.rates 0 t (y : ℤ) ⁻¹' {z} = (∅ : Set Sample) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    intro h
    have hge := DualInfiniteFlow.dualFlow_ge_cemetery E (show (-1 : ℤ) ≤ y by omega) 0 t ω
    omega
  rw [he, measure_empty]


/-- Positive-start dual stationarity follows from the actual original law
and the actual inverse-cut duality; no reflecting dual environment is used. -/
theorem dualTransition_from_zero (E : BoundedPaths.Environment) (s : ℝ) (hs : 0 ≤ s)
    (t : ℝ) (y : ℤ) :
    dualTransition E.rates s (s+t) y = dualTransition E.rates 0 t y := by
  apply Measure.ext_of_Ici
  intro x
  rw [← pathwise_probability_duality E s (s+t) x y,
    ← pathwise_probability_duality E 0 t x y, FlowShift.transition_from_zero E hs t x]


/-- Actual live dual atoms, with no unproved law-identification premise. -/
theorem dualTransition_live_singleton (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (y m : ℕ) :
    dualTransition E.rates 0 t y {(m : ℤ)} =
      ENNReal.ofReal (BoundedPaths.kernel E true t (some y) (some m)) := by
  rw [dualTransition_eq_endpointLaw E t ht y]
  exact endpointLaw_live_singleton E true t ht y m

/-- The actual cemetery probability equals the killed chain's none atom. -/
theorem dualTransition_cemetery_singleton (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (y : ℕ) :
    dualTransition E.rates 0 t y {-1} =
      ENNReal.ofReal (BoundedPaths.kernel E true t (some y) none) := by
  rw [dualTransition_eq_endpointLaw E t ht y]
  exact endpointLaw_cemetery_singleton E true t ht y

/-- Every integer atom is covered: live, cemetery, or strictly below the cemetery. -/
theorem dualTransition_singleton (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (y : ℕ) (z : ℤ) :
    dualTransition E.rates 0 t y {z} =
      if 0 ≤ z then ENNReal.ofReal (BoundedPaths.kernel E true t (some y) (some z.toNat))
      else if z = -1 then ENNReal.ofReal (BoundedPaths.kernel E true t (some y) none) else 0 := by
  by_cases hz : 0 ≤ z
  · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hz
    simp only [ite_eq_left (Int.natCast_nonneg m), Int.toNat_natCast]
    exact dualTransition_live_singleton E t ht y m
  · rw [ite_eq_right hz]
    by_cases he : z = -1
    · subst z
      rw [ite_eq_left rfl]
      exact dualTransition_cemetery_singleton E t ht y
    · rw [ite_eq_right he]
      exact dualTransition_singleton_below_cemetery E t y z (by omega)

/-- Source minimal killed-kernel correspondence at every live endpoint. -/
theorem dualTransition_live_minimal (E : BoundedPaths.Environment) (t : ℝ) (ht : 0 ≤ t)
    (y m : ℕ) :
    dualTransition E.rates 0 t y {(m : ℤ)} =
      KM.transitionMass E.rates true t (BoundedPaths.liveSite E y) (BoundedPaths.liveSite E m) := by
  rw [dualTransition_live_singleton E t ht y m]
  exact FiniteBoxComparison.kernel_matches_minimal E true t ht y m

/-- The same actual killed law holds on any nonnegative-start interval. -/
theorem dualTransition_positive_start_eq_endpointLaw (E : BoundedPaths.Environment)
    (s : ℝ) (hs : 0 ≤ s) (t : ℝ) (ht : 0 ≤ t) (y : ℕ) :
    dualTransition E.rates s (s+t) y = endpointLaw E true t y := by
  rw [dualTransition_from_zero E s hs t y, dualTransition_eq_endpointLaw E t ht y]

end KM.Graphical.DualBirthDeathLaw
