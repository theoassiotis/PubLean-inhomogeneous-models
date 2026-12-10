module

public import KM.NaturalAlternatingHorizon
public import KM.AlternatingGibbsHorizonEscape

/-! Box survival for arbitrary admissible initial arrays supplies the
full mass of the closed-horizon path construction. Negligible escape
also lets each bounded full path cylinder converge to its actual
closed-horizon value, making the transition-product formula available
at every real grid of nonnegative times. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology
namespace KM.NaturalAlternatingHorizon
open AlternatingGeneratorLocality

theorem exhausts (R : Rates) (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hN : NaturalHalfLine R) {d : ℕ} (T : ℝ≥0) (a : State d) (ha : Admissible a) :
    Exhausts R hR hL T a :=
  AlternatingGibbsHorizonEscape.bounded_boxSafe_tendsto_one R hR hL hN a ha T

theorem law_isProbabilityMeasure (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {d : ℕ} (T : ℝ≥0) (a : State d) (ha : Admissible a) :
    IsProbabilityMeasure (law R hR hL T a) :=
  law_probability R hR hL T a (exhausts R hR hL hN T a ha)

theorem law_map_clampPath (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {d : ℕ} {S T : ℝ≥0} (hST : S ≤ T) (a : State d) (ha : Admissible a) :
    (law R hR hL T a).map (clampPath S) = law R hR hL S a :=
  law_restrict_consistent R hR hL hST a
    (exhausts R hR hL hN S a ha) (exhausts R hR hL hN T a ha)

theorem law_eval_eq_pushBlockMass (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {d : ℕ} {t T : ℝ≥0} (ht : t ≤ T) (a b : State d) (ha : Admissible a) :
    law R hR hL T a {f | PathSpace.eval t f = b} = pushBlockMass R t a b := by
  have hm := measurableSet_eq_fun (PathSpace.measurable_eval (α := State d) t)
    (measurable_const (a := b))
  have he : clampPath t ⁻¹' {f : PathSpace.Space (State d) | PathSpace.eval t f = b} =
      {f | PathSpace.eval t f = b} := by
    ext f
    simp only [mem_preimage, mem_ofPred_eq, eval_clampPath, clamp_end]
  rw [← he, ← Measure.map_apply (clampPath_measurable t) hm,
    law_map_clampPath R hR hL hN ht a ha, law_endpoint]

/-- Every bounded full path event on [0,T] has a limit equal to the
constructed path probability as the localized environments exhaust the
box. The same localization index is used for path transport and survival. -/
theorem bounded_event_tendsto (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {d : ℕ} (T : ℝ≥0) (a : State d)
    (escape : Exhausts R hR hL T a) {A : Set (PathSpace.Space (State d))}
    (hA : MeasurableSet A) :
    Tendsto (fun B => BoundedAlternating.pathLaw
      (BoundedRateLocalization.environment R hR hL (B+1)) a (clampSample T ⁻¹' A))
      atTop (𝓝 (law R hR hL T a A)) := by
  let μ : ℕ → Measure (BoundedAlternating.Sample d) :=
    fun B => BoundedAlternating.pathLaw
      (BoundedRateLocalization.environment R hR hL (B+1)) a
  have hu (B : ℕ) : μ B (boxEvent B T) = boxLaw R hR hL B T a univ := by
    rw [boxLaw, boundedBoxLaw_apply _ B T a MeasurableSet.univ, preimage_univ, univ_inter]
  have ha (B : ℕ) :
      μ B (clampSample T ⁻¹' A ∩ boxEvent B T) = boxLaw R hR hL B T a A :=
    (boundedBoxLaw_apply _ B T a hA).symm
  have hsafe : Tendsto (fun B => μ B (boxEvent B T)) atTop (𝓝 (1 : ℝ≥0∞)) := by
    unfold Exhausts at escape
    simpa only [hu, boxLaw, boundedBoxLaw_univ] using escape
  have he (B : ℕ) : μ B (boxEvent B T)ᶜ = 1 - μ B (boxEvent B T) :=
    prob_compl_eq_one_sub (boxEvent_measurable B T)
  have hzero : Tendsto (fun B => μ B (boxEvent B T)ᶜ) atTop (𝓝 0) := by
    simpa only [he, tsub_self] using
      ENNReal.Tendsto.sub (ma := fun _ => 1) tendsto_const_nhds hsafe
        (Or.inl ENNReal.one_ne_top)
  have htend := boxLaw_tendsto R hR hL T a hA
  have hupper : Tendsto (fun B => boxLaw R hR hL B T a A + μ B (boxEvent B T)ᶜ)
      atTop (𝓝 (law R hR hL T a A)) := by
    simpa only [add_zero] using htend.add hzero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le htend hupper
  · intro B
    change boxLaw R hR hL B T a A ≤ μ B (clampSample T ⁻¹' A)
    rw [← ha B]
    exact measure_mono inter_subset_left
  · intro B
    change μ B (clampSample T ⁻¹' A) ≤ boxLaw R hR hL B T a A + μ B (boxEvent B T)ᶜ
    rw [← ha B, ← measure_inter_add_sdiff (clampSample T ⁻¹' A) (boxEvent_measurable B T)]
    have hd : μ B (clampSample T ⁻¹' A \ boxEvent B T) ≤ μ B (boxEvent B T)ᶜ :=
      measure_mono (sdiff_subset_compl _ _)
    gcongr

theorem pushBlockMass_ne_top (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {d : ℕ} (T : ℝ≥0) (a b : State d) :
    pushBlockMass R T a b ≠ ∞ := by
  rw [← law_endpoint R hR hL T a b]
  exact measure_ne_top _ _

theorem bounded_kernel_tendsto (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) {d : ℕ} (T : ℝ≥0) (a b : State d)
    (escape : Exhausts R hR hL T a) :
    Tendsto (fun B => ENNReal.ofReal (BoundedAlternating.kernel
      (BoundedRateLocalization.environment R hR hL (B+1)) d T a b))
      atTop (𝓝 (pushBlockMass R T a b)) := by
  have hm := measurableSet_eq_fun (PathSpace.measurable_eval (α := State d) T)
    (measurable_const (a := b))
  have he : clampSample T ⁻¹' {f : PathSpace.Space (State d) | PathSpace.eval T f = b} =
      {ω | BoundedAlternating.process T ω = b} := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, PathSpace.eval, clampSample,
      PathSpace.pathMap, clamp_end]
  simpa only [he, law_endpoint, AlternatingBoxComparison.pathLaw_endpoint _ T T.2] using
    bounded_event_tendsto R hR hL T a escape hm

/-- Literal finite observation event on actual càdlàg paths. -/
def cylinder {d m : ℕ} (times : Fin m → ℝ≥0) (states : Fin m → State d) :
    Set (PathSpace.Space (State d)) :=
  {f | (fun j => PathSpace.eval (times j) f) = states}

theorem cylinder_measurable {d m : ℕ} (times : Fin m → ℝ≥0) (states : Fin m → State d) :
    MeasurableSet (cylinder times states) :=
  measurableSet_eq_fun (Measurable.of_eval fun j => PathSpace.measurable_eval (times j))
    measurable_const

theorem clampSample_preimage_cylinder {d m : ℕ} {T : ℝ≥0}
    (times : Fin m → ℝ≥0) (hT : ∀ j, times j ≤ T) (states : Fin m → State d) :
    clampSample T ⁻¹' cylinder times states =
      {ω : BoundedAlternating.Sample d | (fun j => BoundedAlternating.process (times j) ω) = states} := by
  ext ω
  change (fun j => BoundedAlternating.process (clamp T (times j)) ω) = states ↔ _
  have he (j : Fin m) : clamp T (times j) = times j := clamp_eq T (times j).2 (hT j)
  simp only [he, mem_ofPred_eq]

/-- Every ordered real-time cylinder has exactly the time-homogeneous
product of the literal minimal push-block transitions. -/
theorem law_cylinder (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {d m : ℕ} (T : ℝ≥0) (x : State d) (hx : Admissible x)
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times) (hT : ∀ j, times j ≤ T)
    (states : Fin (m+1) → State d) (hstate : ∀ j, Admissible (states j)) :
    law R hR hL T x (cylinder times states) =
      pushBlockMass R (times 0) x (states 0) *
        ∏ j : Fin m, pushBlockMass R ((times j.succ : ℝ) - times j.castSucc)
          (states j.castSucc) (states j.succ) := by
  let diff (j : Fin m) : ℝ≥0 :=
    ⟨(times j.succ : ℝ) - times j.castSucc,
      sub_nonneg.mpr (hmono (Fin.castSucc_le_succ j))⟩
  let E B := BoundedRateLocalization.environment R hR hL (B+1)
  have hn (B : ℕ) (t : ℝ≥0) (a b : State d) : 0 ≤ BoundedAlternating.kernel (E B) d t a b :=
    (BoundedAlternating.kernel_stochasticSemigroup (E B) d).1 t t.2 a b
  have hf (B : ℕ) :
      BoundedAlternating.pathLaw (E B) x (clampSample T ⁻¹' cylinder times states) =
        ENNReal.ofReal (BoundedAlternating.kernel (E B) d (times 0) x (states 0)) *
          ∏ j : Fin m, ENNReal.ofReal (BoundedAlternating.kernel (E B) d (diff j)
            (states j.castSucc) (states j.succ)) := by
    rw [clampSample_preimage_cylinder times hT states,
      BoundedAlternating.pathLaw_fdd _ _ times hmono, DetStructures.Path.fdd_delta,
      ENNReal.ofReal_mul (hn B (times 0) x (states 0)), ENNReal.ofReal_prod_of_nonneg]
    · rfl
    · intro j _
      exact hn B (diff j) _ _
  have hlim := bounded_event_tendsto R hR hL T x (exhausts R hR hL hN T x hx)
    (cylinder_measurable times states)
  change Tendsto (fun B => BoundedAlternating.pathLaw (E B) x
    (clampSample T ⁻¹' cylinder times states)) atTop _ at hlim
  simp only [hf] at hlim
  have hfirst := bounded_kernel_tendsto R hR hL (times 0) x (states 0)
    (exhausts R hR hL hN (times 0) x hx)
  have hlast := ENNReal.tendsto_finsetProd_of_ne_top (Finset.univ : Finset (Fin m))
    (fun j _ => bounded_kernel_tendsto R hR hL (diff j) (states j.castSucc) (states j.succ)
      (exhausts R hR hL hN (diff j) (states j.castSucc) (hstate j.castSucc)))
    (fun j _ => pushBlockMass_ne_top R hR hL (diff j) _ _)
  exact tendsto_nhds_unique hlim (ENNReal.Tendsto.mul hfirst
    (Or.inr (ENNReal.prod_ne_top fun j _ => pushBlockMass_ne_top R hR hL (diff j) _ _)) hlast
    (Or.inr (pushBlockMass_ne_top R hR hL (times 0) _ _)))

end KM.NaturalAlternatingHorizon
