module

public import KM.NaturalSpectralApproximation
public import KM.AdmissibleSpectralMeasure
public import KM.Graphical.NaturalRateApproximation
public import KM.Graphical.BoundedDualGraphicalLaw

/-! Noncompact half-line transition formulas. The bounded transition and
its actual spectral integral converge to their natural-rate counterparts
along the same localization sequence. The cemetery is handled in the
graphical convergence before restricting to the requested live endpoints. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory Set Polynomial
open scoped Topology ENNReal
namespace KM.NaturalSpectralApproximation
open BoundedRateLocalization Graphical HalfLineChambers

/-- The full localization sequence converges to the actual natural minimal
transition, for reflected original and killed dual live endpoints. -/
theorem localized_transition_tendsto (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    Tendsto (fun M =>
      let E := environment R hR hL (M+1)
      transition E.rates dual t (BoundedPaths.liveSite E n) (BoundedPaths.liveSite E m)) atTop
      (𝓝 (transition R dual t (natSite R hL n) (natSite R hL m))) := by
  have h := NaturalRateApproximation.endpoint_tendsto R hR hL hN dual t ht n {(m : ℤ)}
  simp only [mem_singleton_iff] at h
  have hRmass : Graphical.law (activeRates R dual)
      {ω | InfiniteFlow.flow (activeRates R dual) 0 t n ω = (m : ℤ)} =
        transitionMass R dual t (natSite R hL n) (natSite R hL m) := by
    cases dual
    · exact NaturalGraphicalStabilization.flow_endpoint_eq_transitionMass R hR hL hN t ht n m
    · exact NaturalDualFiniteLaw.flow_endpoint_eq_transitionMass R hR hL hN t ht n m
  have hEmass (M : ℕ) :
      Graphical.law (activeRates (localizedRates R (M+1)) dual)
        {ω | InfiniteFlow.flow (activeRates (localizedRates R (M+1)) dual) 0 t n ω = (m : ℤ)} =
          let E := environment R hR hL (M+1)
          transitionMass E.rates dual t (BoundedPaths.liveSite E n) (BoundedPaths.liveSite E m) := by
    let E := environment R hR hL (M+1)
    cases dual
    · change Graphical.law E.rates {ω | InfiniteFlow.flow E.rates 0 t n ω = (m : ℤ)} = _
      calc
        _ = SiegmundFlow.transition E.rates 0 t n {(m : ℤ)} := by
          rw [SiegmundFlow.transition_apply _ _ _ _ (measurableSet_singleton _)]
          rfl
        _ = DualBirthDeathLaw.endpointLaw E false t n {(m : ℤ)} :=
          congrArg (fun μ : Measure ℤ => μ {(m : ℤ)})
            (DualBirthDeathLaw.original_transition_eq_endpointLaw E t ht n)
        _ = _ := (DualBirthDeathLaw.endpointLaw_live_singleton E false t ht n m).trans
          (FiniteBoxComparison.kernel_matches_minimal E false t ht n m)
    · exact BoundedDualGraphicalLaw.flow_live_minimal E t ht n m
  simp only [hRmass,hEmass] at h
  exact (ENNReal.tendsto_toReal (transition_finite hR hL dual t ht _ _)).comp h

/-- The literal Karlin–McGregor spectral integral for the actual natural
minimal transition. It uses the same limiting original spectral measure
for both parities, with the prescribed density for the killed dual. -/
theorem transition_eq_integral_of_weak_limit {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {μ : ProbabilityMeasure ℝ}
    (hweak : Tendsto (approximation R hR hL ∘ φ) atTop (𝓝 μ))
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    transition R dual t (natSite R hL n) (natSite R hL m) =
      weight (activeRates R dual) m *
        ∫ x, Real.exp (-t*x) * (Q R dual n).eval x * (Q R dual m).eval x
          ∂(if dual then dualSpectralMeasure R (μ : Measure ℝ) else (μ : Measure ℝ)) := by
  let p := Q R dual n * Q R dual m
  let I (M : ℕ) := ∫ x, Real.exp (-t*x) * p.eval x
    ∂BoundedSpectralMeasure.activeMeasure (environment R hR hL (φ M+1)) dual
  let J := ∫ x, Real.exp (-t*x) * p.eval x
    ∂(if dual then dualSpectralMeasure R (μ : Measure ℝ) else (μ : Measure ℝ))
  let w := weight (activeRates R dual) m
  have hIJ : Tendsto I atTop (𝓝 J) :=
    exponential_polynomial_active_of_weak_limit hR hL hφ hweak dual t ht p
  have he : (fun M =>
      let E := environment R hR hL (φ M+1)
      transition E.rates dual t (BoundedPaths.liveSite E n) (BoundedPaths.liveSite E m))
        =ᶠ[atTop] (fun M => w * I M) := by
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (max n m))] with M hM
    let E := environment R hR hL (φ M+1)
    change transition E.rates dual t (BoundedPaths.liveSite E n) (BoundedPaths.liveSite E m) =
      w * I M
    rw [BoundedSpectralMeasure.transition_eq_integral E dual t ht n m]
    have hn : Q E.rates dual n = Q R dual n := localized_Q_eq R dual n (φ M+1) (by omega)
    have hm : Q E.rates dual m = Q R dual m := localized_Q_eq R dual m (φ M+1) (by omega)
    have hw : weight (activeRates E.rates dual) m = w := localized_weight_eq R dual m (φ M+1) (by omega)
    simp only [hn,hm,hw,I,p,eval_mul,mul_assoc,E]
  have htr := (localized_transition_tendsto R hR hL hN dual t ht n m).comp hφ.tendsto_atTop
  have h := tendsto_nhds_unique htr ((tendsto_const_nhds (x := w)).mul hIJ |>.congr' he.symm)
  simpa only [J,p,eval_mul,mul_assoc] using h

/-- Actual source spectral representation for both active parities with
one original spectral measure, without a compact-support premise. -/
theorem exists_spectralMeasure_transition_eq_integral {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (hN : NaturalHalfLine R) :
    ∃ w : Measure ℝ, SpectralMeasureSpec R w ∧
      ∀ dual t, 0 ≤ t → ∀ n m : ℕ,
        transition R dual t (natSite R hL n) (natSite R hL m) =
          weight (activeRates R dual) m *
            ∫ x, Real.exp (-t*x) * (Q R dual n).eval x * (Q R dual m).eval x
              ∂(if dual then dualSpectralMeasure R w else w) := by
  obtain ⟨μ,φ,hφ,hweak,hμ⟩ := exists_weak_subsequence hR hL
  exact ⟨μ,hμ,fun dual t ht n m => transition_eq_integral_of_weak_limit hR hL hN hφ hweak dual t ht n m⟩

/-- The source §6 transition formula against any supplied actual spectral
measure, with uniqueness secured on the admissible half-line. In the killed
dual case the measure is the prescribed x/λ(0) density of that same w. -/
theorem transition_eq_integral {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    transition R dual t (natSite R hL n) (natSite R hL m) =
      weight (activeRates R dual) m *
        ∫ x, Real.exp (-t*x) * (Q R dual n).eval x * (Q R dual m).eval x
          ∂(if dual then dualSpectralMeasure R w else w) := by
  obtain ⟨ν,hν,hformula⟩ := exists_spectralMeasure_transition_eq_integral hA.1 hL
    (by simpa only [hL] using hA.2)
  rw [AdmissibleSpectralMeasure.measure_unique R hL hA hw hν]
  exact hformula dual t ht n m

#print axioms localized_transition_tendsto
#print axioms transition_eq_integral_of_weak_limit
#print axioms exists_spectralMeasure_transition_eq_integral
#print axioms transition_eq_integral
end KM.NaturalSpectralApproximation
