module

public import KM.JacobiSpectral
public import KM.PolynomialBasis

/-! Stabilization of every polynomial moment of the actual finite Jacobi
measures. No common rate bound or compact enclosure is assumed. This is a
prerequisite for an unbounded compactness construction, not a claim of
unbounded spectral existence or determinacy. -/
@[expose] public section
noncomputable section
open MeasureTheory Polynomial Filter
open scoped Topology BigOperators
namespace KM.JacobiMoments

theorem exists_eventual_integral {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (p : Polynomial ℝ) :
    ∃ a : ℝ, ∀ᶠ N : ℕ in atTop, (∫ x, p.eval x ∂JacobiSpectral.measure R N) = a := by
  have hp : p ∈ Submodule.span ℝ (Set.range (PolynomialBasis.basis R hR false)) := by
    rw [(PolynomialBasis.basis R hR false).span_eq]
    trivial
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨n, rfl⟩ := hq
    refine ⟨if n = 0 then 1 else 0, ?_⟩
    filter_upwards [eventually_ge_atTop n] with N hn
    simpa using JacobiSpectral.integral_Q_product hR hL N n 0 hn (Nat.zero_le _)
  | zero => exact ⟨0, by simp⟩
  | add p q hp hq ihp ihq =>
    obtain ⟨a, ha⟩ := ihp
    obtain ⟨b, hb⟩ := ihq
    refine ⟨a + b, ?_⟩
    filter_upwards [ha, hb] with N hNa hNb
    simp only [eval_add]
    rw [integral_add (JacobiSpectral.integrable_measure R N _)
      (JacobiSpectral.integrable_measure R N _), hNa, hNb]
  | smul c p hp ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨c * a, ?_⟩
    filter_upwards [ha] with N hNa
    simp [eval_smul, integral_const_mul, hNa]

/-- A moment value is selected only after its eventual constancy has been
proved from the actual finite matrix measures. -/
def moment {R : Rates} (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (p : Polynomial ℝ) : ℝ := (exists_eventual_integral hR hL p).choose

theorem integral_eventually_eq_moment {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (p : Polynomial ℝ) :
    ∀ᶠ N : ℕ in atTop, (∫ x, p.eval x ∂JacobiSpectral.measure R N) = moment hR hL p :=
  (exists_eventual_integral hR hL p).choose_spec

theorem moment_eq_of_eventually {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (p : Polynomial ℝ) (a : ℝ)
    (ha : ∀ᶠ N : ℕ in atTop, (∫ x, p.eval x ∂JacobiSpectral.measure R N) = a) :
    moment hR hL p = a := by
  obtain ⟨N, hN, haN⟩ := ((integral_eventually_eq_moment hR hL p).and ha).exists
  exact hN.symm.trans haN

/-- All finite Jacobi polynomial moments have an actual uniform finite bound,
including the finitely many small truncations before stabilization. -/
theorem exists_uniform_integral_bound {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (p : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, |∫ x, p.eval x ∂JacobiSpectral.measure R N| ≤ C := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (integral_eventually_eq_moment hR hL p)
  let C := |moment hR hL p| +
    ∑ N ∈ Finset.range N₀, |∫ x, p.eval x ∂JacobiSpectral.measure R N|
  refine ⟨C, add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
  intro N
  by_cases hN : N₀ ≤ N
  · rw [hN₀ N hN]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · have hmem : N ∈ Finset.range N₀ := Finset.mem_range.mpr (lt_of_not_ge hN)
    have hle : |∫ x, p.eval x ∂JacobiSpectral.measure R N| ≤
        ∑ k ∈ Finset.range N₀, |∫ x, p.eval x ∂JacobiSpectral.measure R k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (∫ x, p.eval x ∂JacobiSpectral.measure R k)) hmem
    exact hle.trans (le_add_of_nonneg_left (abs_nonneg (moment hR hL p)))

end KM.JacobiMoments
