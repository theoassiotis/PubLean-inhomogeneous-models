module

public import InhomogeneousModels.BridgeRHPCauchyUniform
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! Compact off-contour form of the uniform estimate in Proposition 13.16. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Topology
namespace InhomogeneousModels.BridgeRHP.Cauchy

/-- A compact set disjoint from a circle has a positive uniform separation
from that circle. The bound is obtained from the scalar radial gap. -/
theorem compact_circle_distance_pos {K : Set ℂ} (hK : IsCompact K) {r : ℝ}
    (hOff : ∀ z ∈ K, ‖z‖ ≠ r) :
    ∃ δ > 0, ∀ z ∈ K, ∀ s ∈ Circle r, δ ≤ ‖s-z‖ := by
  by_cases hn : K.Nonempty
  · have hc : Continuous (fun z : ℂ => |r - ‖z‖|) :=
      (continuous_const.sub continuous_norm).abs
    obtain ⟨z₀, hz₀, hm⟩ := hK.exists_isMinOn hn hc.continuousOn
    refine ⟨|r-‖z₀‖|, abs_pos.mpr (sub_ne_zero.mpr (hOff z₀ hz₀).symm), ?_⟩
    intro z hz s hs
    exact (hm hz).trans (norm_radius_gap_le hs z)
  · exact ⟨1, zero_lt_one, fun z hz => (hn ⟨z,hz⟩).elim⟩

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable {r R : ℝ}

/-- The source's exponential error bound, uniform on any compact subset
of the complement of the two jump circles. -/
theorem eventually_eval_sub_norm_le_on_compact
    (hr : 0 < r) (h : r < R)
    {F : ℕ → Sections A r R} (d : ∀ n, AlternatingJumps (F n))
    {q BInner BOuter seedBound : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hInner : ∀ n, ‖(d n).wInner‖ ≤ BInner * q^n)
    (hOuter : ∀ n, ‖(d n).wOuter‖ ≤ BOuter * q^n)
    (hseed : ∀ n, ‖(d n).seed‖ ≤ seedBound)
    {K : Set ℂ} (hK : IsCompact K) (hOff : ∀ z ∈ K, ‖z‖ ≠ r ∧ ‖z‖ ≠ R) :
    ∃ C ≥ 0, ∀ᶠ n in atTop, ∀ z ∈ K,
      ‖(F n).eval z - (F n).atInfinity‖ ≤ C*q^n := by
  obtain ⟨δr,hδr,hir⟩ := compact_circle_distance_pos hK (fun z hz => (hOff z hz).1)
  obtain ⟨δR,hδR,hoR⟩ := compact_circle_distance_pos hK (fun z hz => (hOff z hz).2)
  let C := 2 * seedBound * ((r/δr) * BInner + (R/δR) * BOuter)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  have he := eventually_eval_sub_norm_le_exp hr h d hq0 hq1 hInner hOuter hseed hδr hδR
  filter_upwards [he] with n hn z hz
  exact (hn z (hir z hz) (hoR z hz)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq0 n))

end InhomogeneousModels.BridgeRHP.Cauchy
