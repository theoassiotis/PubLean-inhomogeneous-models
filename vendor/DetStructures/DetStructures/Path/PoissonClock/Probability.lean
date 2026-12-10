module

public import DetStructures.Path.PoissonClock.Definitions
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The actual product space of exponential holding times and its nonexplosion. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set

namespace DetStructures.Path.Clock

/-- Independent exponential holding times with rate `c`. -/
def clockMeasure (c : ℝ) : Measure Space :=
  Measure.infinitePi (fun _ : ℕ => expMeasure c)

theorem clockMeasure_probability {c : ℝ} (hc : 0 < c) :
    IsProbabilityMeasure (clockMeasure c) := by
  let := isProbabilityMeasure_expMeasure hc
  unfold clockMeasure
  infer_instance

theorem map_gap {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (clockMeasure c).map (fun ω => ω k) = expMeasure c := by
  let := isProbabilityMeasure_expMeasure hc
  exact Measure.infinitePi_map_eval _ k

theorem independent_gaps {c : ℝ} (hc : 0 < c) :
    iIndepFun (fun k (ω : Space) => ω k) (clockMeasure c) := by
  let := isProbabilityMeasure_expMeasure hc
  exact iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)

theorem expMeasure_ae_pos {c : ℝ} (hc : 0 < c) :
    ∀ᵐ x ∂expMeasure c, 0 < x := by
  let := isProbabilityMeasure_expMeasure hc
  rw [ae_iff]
  simp only [not_lt]
  change expMeasure c (Iic 0) = 0
  rw [← ofReal_cdf, cdf_expMeasure_eq hc]
  simp

theorem ae_positive_gaps {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂clockMeasure c, ∀ k, 0 < ω k := by
  apply ae_all_iff.2
  intro k
  apply ae_of_ae_map (measurable_pi_apply k).aemeasurable
  rw [map_gap hc]
  exact expMeasure_ae_pos hc

theorem measure_gap_gt {c : ℝ} (hc : 0 < c) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    clockMeasure c {ω | t < ω k} = ENNReal.ofReal (Real.exp (-(c * t))) := by
  let := isProbabilityMeasure_expMeasure hc
  have hm : clockMeasure c {ω | t < ω k} = expMeasure c (Ioi t) := by
    rw [← map_gap hc k, Measure.map_apply (measurable_pi_apply k) measurableSet_Ioi]
    rfl
  rw [hm, ← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
    measure_univ, ← ofReal_cdf, cdf_expMeasure_eq hc, ite_eq_left ht]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub]
  · congr 1
    ring
  · exact sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le ht)))

/-- An elementary deterministic nonexplosion criterion. -/
theorem tendsto_epoch_of_frequently_gap_gt_one {ω : Space}
    (hω : ∀ k, 0 ≤ ω k) (hfreq : ∃ᶠ k in atTop, 1 < ω k) :
    Tendsto (epoch ω) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg hω).1
  intro hsum
  have hsmall : ∀ᶠ k in atTop, ω k < 1 :=
    (tendsto_order.1 hsum.tendsto_atTop_zero).2 1 (by norm_num)
  exact hfreq (hsmall.mono fun k hk => not_lt_of_ge hk.le)

theorem ae_epoch_tendsto {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂clockMeasure c, Tendsto (epoch ω) atTop atTop := by
  let := clockMeasure_probability hc
  let s : ℕ → Set Space := fun k => {ω | 1 < ω k}
  have hs : ∀ k, MeasurableSet (s k) := fun k =>
    measurableSet_lt measurable_const (measurable_pi_apply k)
  have hi : iIndepSet s (clockMeasure c) := by
    apply (iIndepSet_iff_meas_biInter hs).2
    intro K
    exact (independent_gaps hc).measure_inter_preimage_eq_mul K
      (sets := fun _ => Ioi 1) (fun _ _ => measurableSet_Ioi)
  have hsum : (∑' k, clockMeasure c (s k)) = ∞ := by
    have hval : ∀ k, clockMeasure c (s k) = ENNReal.ofReal (Real.exp (-c)) := by
      intro k
      simpa [s] using measure_gap_gt hc k (show (0 : ℝ) ≤ 1 by norm_num)
    simp_rw [hval]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by positivity)
  have hlim : ∀ᵐ ω ∂clockMeasure c, ω ∈ limsup s atTop := by
    apply (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hs)).2
    exact measure_limsup_eq_one hs hi hsum
  filter_upwards [ae_positive_gaps hc, hlim] with ω hpos hω
  apply tendsto_epoch_of_frequently_gap_gt_one (fun k => (hpos k).le)
  exact mem_limsup_iff_frequently_mem.1 hω

theorem ae_goodClock {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂clockMeasure c, GoodClock ω := by
  filter_upwards [ae_positive_gaps hc, ae_epoch_tendsto hc] with ω hpos hdiv
  exact ⟨hpos, hdiv⟩

theorem measure_count_zero {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    clockMeasure c {ω | count t ω = 0} = ENNReal.ofReal (Real.exp (-(c * t))) := by
  have he : {ω : Space | count t ω = 0} =ᵐ[clockMeasure c] {ω | t < ω 0} := by
    filter_upwards [ae_goodClock hc] with ω hω
    simp only [count_eq_iff hω ht 0, epoch_zero,
      epoch_succ, zero_add, ht, true_and]
  rw [measure_congr he]
  exact measure_gap_gt hc 0 ht

end DetStructures.Path.Clock
