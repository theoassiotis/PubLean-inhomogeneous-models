module

public import KM.ScalingHeatDomination
public import KM.ScalingPoissonLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The actual scaled contour remainder converges with half weight at
the threshold, on both original and dual spectral measures. The proof
uses the Poisson tail limit and a fixed factorial-moment majorant. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace KM.ScalingLimit
open BoundedPaths TaylorKernelRemainder ScalingHeatRemainder

/-- Limiting integrand for the part of the contour that is subtracted. -/
def saddleIntegrand (E : Environment) (α : ℝ) (z z' : Point) (s : ℝ) : ℂ :=
  (saddleWeight α s : ℂ) * rowWeight E z.1.isDual z.2 s *
    (s : ℂ)^((z.1.second:ℤ)-z'.1.second) * polyValue E.rates z'.1.isDual z'.2 (s : ℂ)

theorem measurable_saddleIntegrand (E : Environment) (α : ℝ) (z z' : Point) :
    Measurable (saddleIntegrand E α z z') := by
  have hw : Measurable (saddleWeight α) := by
    unfold saddleWeight
    exact measurable_const.piecewise (measurableSet_lt measurable_const measurable_id)
      (measurable_const.piecewise (measurableSet_singleton α) measurable_const)
  have hp : Continuous (fun s : ℝ => polyValue E.rates z'.1.isDual z'.2 (s : ℂ)) := by
    simp_rw [polyValue, Polynomial.eval₂_eq_eval_map]
    fun_prop
  unfold saddleIntegrand
  exact ((((Complex.continuous_ofReal.measurable.comp hw).mul
    (continuous_rowWeight E z.1.isDual z.2).measurable).mul
      (Complex.continuous_ofReal.measurable.pow_const _)).mul hp.measurable)

theorem tendsto_scaledRemainder_at (E : Environment) (τ η : ℝ)
    (hτ : 0 < τ) (hη : 0 < η) (z z' : Point) (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun N : ℕ => scaledRemainder E τ η z z' N s) atTop
      (𝓝 (saddleIntegrand E (η/τ) z z' s)) := by
  by_cases h0 : s = 0
  · subst s
    simpa only [scaledRemainder_zero, saddleIntegrand, saddleWeight_of_lt (div_pos hη hτ),
      Complex.ofReal_zero, zero_mul] using (tendsto_const_nhds (x := (0:ℂ))
        (f := (atTop : Filter ℕ)))
  let d : ℤ := (z.1.second : ℤ)-z'.1.second
  let p := Q E.rates z'.1.isDual z'.2
  let J := Finset.range (p.natDegree+1)
  let c (j : ℕ) : ℂ := (s:ℂ)^(d+j) * (p.coeff j : ℂ)
  let u (N j : ℕ) : ℝ := ScalingPoisson.tail ((N:ℝ)*τ*s)
    (displacement η N + z'.1.second-j)
  have hu (j : ℕ) : Tendsto (fun N => u N j) atTop (𝓝 (saddleWeight (η/τ) s)) := by
    have he : (if s < η/τ then 0 else if s = η/τ then (1/2:ℝ) else 1) =
        saddleWeight (η/τ) s := by
      rcases lt_trichotomy s (η/τ) with h | rfl | h
      · simp [h]
      · simp
      · simp [h, not_lt_of_ge h.le, h.ne']
    rw [← he]
    exact ScalingPoisson.tendsto_tail_natFloor hτ hη hs z'.1.second j
  have hsums : Tendsto (fun N : ℕ => ∑ j ∈ J, c j * (u N j : ℂ)) atTop
      (𝓝 (∑ j ∈ J, c j * (saddleWeight (η/τ) s : ℂ))) := by
    exact tendsto_finsetSum _ (fun j _ => ((Complex.continuous_ofReal.continuousAt.tendsto).comp
      (hu j)).const_mul (c j))
  have h := hsums.const_mul (rowWeight E z.1.isDual z.2 s)
  have heq : (fun N => scaledRemainder E τ η z z' N s) =
      fun N => rowWeight E z.1.isDual z.2 s * ∑ j ∈ J, c j * (u N j : ℂ) :=
    funext fun N => scaledRemainder_eq_poisson E τ η z z' N h0
  rw [heq]
  convert h using 1
  unfold saddleIntegrand
  rw [← Finset.sum_mul]
  have hsum : ∑ j ∈ J, c j = (s : ℂ)^d * polyValue E.rates z'.1.isDual z'.2 (s : ℂ) :=
    sum_column_zpow E z'.1.isDual z'.2 d h0
  rw [hsum]
  congr 1
  dsimp only [d]
  ring

private theorem activeSupport_subset (E : Environment) (dual : Bool) :
    (BoundedSpectralMeasure.activeMeasure E dual).support ⊆ Icc 0 (3*E.clock) := by
  cases dual
  · exact BoundedSpectralMeasure.support_subset E
  · exact (dualSpectralMeasure_support_subset E.rates _).trans
      (BoundedSpectralMeasure.support_subset E)

private theorem ae_activeSupport (E : Environment) (dual : Bool) :
    ∀ᵐ s ∂BoundedSpectralMeasure.activeMeasure E dual, s ∈ Icc 0 (3*E.clock) := by
  filter_upwards [(BoundedSpectralMeasure.activeMeasure E dual).support_mem_ae] with s hs
  exact activeSupport_subset E dual hs

theorem integrable_saddleIntegrand (E : Environment) (τ η : ℝ)
    (hτ : 0 < τ) (hη : 0 < η) (z z' : Point) :
    Integrable (saddleIntegrand E (η/τ) z z')
      (BoundedSpectralMeasure.activeMeasure E z.1.isDual) := by
  let ν := BoundedSpectralMeasure.activeMeasure E z.1.isDual
  let : IsProbabilityMeasure ν := (BoundedSpectralMeasure.active_specification E z.1.isDual).1
  obtain ⟨C, _, hC⟩ := eventually_bounded_scaledRemainder E τ η hτ hη z z'
  apply (integrable_const C).mono' (measurable_saddleIntegrand E _ z z').aestronglyMeasurable
  filter_upwards [ae_activeSupport E z.1.isDual] with s hs
  exact le_of_tendsto ((tendsto_scaledRemainder_at E τ η hτ hη z z' s hs.1).norm)
    (hC.mono fun N hN => hN s hs)

theorem tendsto_scaled_remainderIntegral (E : Environment) (τ η : ℝ)
    (hτ : 0 < τ) (hη : 0 < η) (z z' : Point) :
    Tendsto (fun N : ℕ => remainderIntegral E z.1.isDual z'.1.isDual ((N:ℝ)*τ)
      (displacement η N+z.1.second) (displacement η N+z'.1.second) z.2 z'.2)
      atTop (𝓝 (∫ s, saddleIntegrand E (η/τ) z z' s
        ∂BoundedSpectralMeasure.activeMeasure E z.1.isDual)) := by
  let ν := BoundedSpectralMeasure.activeMeasure E z.1.isDual
  let : IsProbabilityMeasure ν := (BoundedSpectralMeasure.active_specification E z.1.isDual).1
  obtain ⟨C, _, hC⟩ := eventually_bounded_scaledRemainder E τ η hτ hη z z'
  change Tendsto (fun N => ∫ s, scaledRemainder E τ η z z' N s ∂ν) atTop _
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall (fun N => (continuous_remainderIntegrand E _ _ _ _ _ _ _).aestronglyMeasurable))
  · exact hC.mono (fun N hN => (ae_activeSupport E z.1.isDual).mono (fun s hs => hN s hs))
  · exact integrable_const C
  · exact (ae_activeSupport E z.1.isDual).mono
      (fun s hs => tendsto_scaledRemainder_at E τ η hτ hη z z' s hs.1)

end KM.ScalingLimit
