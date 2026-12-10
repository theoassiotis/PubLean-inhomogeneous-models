module
public import KM.Graphical.NaturalNonnegativeFlow
public import KM.Graphical.NaturalDualStabilization
/-! One common sample event supports the actual killed source dual for all
nonnegative real starting times. Its wall arrow is retained, and −1 is the
absorbing cemetery. The auxiliary reflecting process is used only through
the already proved finite-driver upper localization theorem. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
namespace KM.Graphical.NaturalDualNonnegativeFlow
open FiniteFlow InfiniteFlow NaturalNonnegativeFlow

/-- Fixed-start source killed-dual finite stabilization follows from the
actual residual-clock law, with no natural-boundary premise on dual rates. -/
theorem ae_shifted_finite_stabilization (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice=.halfLine) (hN : NaturalHalfLine R)
    (s T : ℝ) (hs : 0 ≤ s) (hT : 0 ≤ T) (n : ℕ) :
    ∀ᵐ ω ∂law (dualRates R), ∃ B : ℕ,
      ∀ N ≥ B, ∀ u, 0 ≤ u → u ≤ T →
        finite (dualRates R) (box N) s (s+u) n ω=
          finite (dualRates R) (box B) s (s+u) n ω := by
  have hshift : ∀ᵐ ω ∂law (dualRates R), ∃ B : ℕ,
      ∀ N ≥ B, ∀ u, 0 ≤ u → u ≤ T →
        finite (dualRates R) (box N) 0 u n (FlowShift.futureSample s ω)=
          finite (dualRates R) (box B) 0 u n (FlowShift.futureSample s ω) := by
    have h0 : ∀ᵐ ω ∂law (dualRates R), ∃ B : ℕ,
        ∀ N ≥ B, ∀ u, 0 ≤ u → u ≤ T →
          finite (dualRates R) (box N) 0 u n ω=finite (dualRates R) (box B) 0 u n ω := by
      filter_upwards [NaturalDualStabilization.ae_horizon_stabilization R hR hL hN T hT n] with ω hω
      obtain ⟨B,_,_,hB,_⟩ := hω
      exact ⟨B,hB⟩
    rw [← FlowShift.map_futureSample (dualRates R) hs] at h0
    exact ae_of_ae_map (FlowShift.futureSample_measurable s).aemeasurable h0
  filter_upwards [hshift,ae_noSimultaneous (dualRates R),ae_all_good (dualRates R)] with ω hω hn hg
  obtain ⟨B,hB⟩ := hω
  have he (N : ℕ) (u : ℝ) :
      finite (dualRates R) (box N) 0 u n (FlowShift.futureSample s ω)=
        finite (dualRates R) (box N) s (s+u) n ω := by
    simpa only [add_zero] using FlowShift.finite_translation (s := s) (a := 0) (b := u)
      hs le_rfl hg hn (box N) n
  refine ⟨B,?_⟩
  intro N hN u hu huT
  rw [← he N u,← he B u]
  exact hB N hN u hu huT

theorem ae_rationalGood (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    (hN : NaturalHalfLine R) : ∀ᵐ ω ∂law (dualRates R), RationalGood (dualRates R) ω := by
  have ha : ∀ᵐ ω ∂law (dualRates R), ∀ q : ℚ, 0 ≤ q → ∀ n K : ℕ, ∃ B : ℕ,
      ∀ N ≥ B, ∀ u : ℝ, (q : ℝ) ≤ u → u ≤ (q : ℝ)+K →
        finite (dualRates R) (box N) q u n ω=finite (dualRates R) (box B) q u n ω := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : 0 ≤ q
    · have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
      have hn := ae_all_iff.mpr fun n : ℕ => ae_all_iff.mpr fun K : ℕ =>
        ae_shifted_finite_stabilization R hR hL hN q K hq' (Nat.cast_nonneg K) n
      filter_upwards [hn] with ω hω _ n K
      obtain ⟨B,hB⟩ := hω n K
      refine ⟨B,?_⟩
      intro N hN u hqu huK
      simpa only [add_sub_cancel] using hB N hN (u-(q : ℝ)) (by linarith) (by linarith)
    · exact ae_of_all _ (fun _ => by simp [hq])
  filter_upwards [ae_noSimultaneous (dualRates R),ha] with ω hn hω
  refine ⟨hn,?_⟩
  intro q hq x K
  by_cases hx : 0 ≤ x
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hx
    exact hω q hq n K
  · refine ⟨0,?_⟩
    intro N _ u _ _
    rw [finite_negative_fixed (dualRates R) hL ω _ _ _ x (not_le.mp hx),
      finite_negative_fixed (dualRates R) hL ω _ _ _ x (not_le.mp hx)]

theorem ae_nonnegativeGood (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    (hN : NaturalHalfLine R) : ∀ᵐ ω ∂law (dualRates R), NonnegativeGood (dualRates R) ω := by
  filter_upwards [ae_rationalGood R hR hL hN] with ω hω
  exact nonnegativeGood_of_rationalGood hω

theorem flow_ge_cemetery {R : Rates} {ω : Sample} (hg : NonnegativeGood (dualRates R) ω)
    (hL : R.lattice=.halfLine) (s : ℝ) (hs : 0 ≤ s) (t : ℝ) (x : ℤ) (hx : -1 ≤ x) :
    -1 ≤ flow (dualRates R) s t x ω := by
  obtain ⟨N,hN⟩ := (eventually_finite_eq hg s hs t x).exists
  rw [← hN]
  exact NaturalDualComparison.finite_dual_ge_cemetery R hL ω _ s t x hx

/-- All-start composition, order, permanent coalescence and càdlàg paths
hold simultaneously, while the actual killed dual remains above cemetery. -/
theorem ae_flow_properties (R : Rates) (hR : PositiveRates R) (hL : R.lattice=.halfLine)
    (hN : NaturalHalfLine R) : ∀ᵐ ω ∂law (dualRates R),
      NonnegativeGood (dualRates R) ω ∧
      (∀ s u t : ℝ, 0 ≤ s → s ≤ u → u ≤ t → ∀ x,
        flow (dualRates R) s t x ω=flow (dualRates R) u t (flow (dualRates R) s u x ω) ω) ∧
      (∀ s : ℝ, 0 ≤ s → ∀ t, Monotone (fun x => flow (dualRates R) s t x ω)) ∧
      (∀ s u t : ℝ, 0 ≤ s → s ≤ u → u ≤ t → ∀ x y,
        flow (dualRates R) s u x ω=flow (dualRates R) s u y ω →
          flow (dualRates R) s t x ω=flow (dualRates R) s t y ω) ∧
      (∀ s : ℝ, 0 ≤ s → ∀ x, IsCadlag (fun t => flow (dualRates R) s t x ω)) ∧
      (∀ s : ℝ, 0 ≤ s → ∀ t x, -1 ≤ x → -1 ≤ flow (dualRates R) s t x ω) ∧
      (∀ s t : ℝ, flow (dualRates R) s t (-1) ω = -1) := by
  filter_upwards [ae_nonnegativeGood R hR hL hN] with ω hg
  exact ⟨hg,fun _ _ _ hs hsu hut x => flow_comp hg hs hsu hut x,
    fun s hs t => flow_monotone hg s hs t,
    fun _ _ _ hs hsu hut _ _ hm => flow_permanent_coalescence hg hs hsu hut hm,
    fun s hs x => flow_isCadlag hg s hs x,
    fun s hs t x hx => flow_ge_cemetery hg hL s hs t x hx,
    fun s t => flow_negative_fixed (dualRates R) hL ω s t (-1) (by norm_num)⟩

#print axioms ae_shifted_finite_stabilization
#print axioms ae_nonnegativeGood
#print axioms ae_flow_properties
end KM.Graphical.NaturalDualNonnegativeFlow
