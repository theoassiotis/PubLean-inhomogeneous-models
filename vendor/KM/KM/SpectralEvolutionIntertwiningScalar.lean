module

public import KM.SpectralEvolutionPolynomial
public import KM.NaturalSpectralExpansion
public import KM.BackwardMomentPropagation

/-! The scalar convolutions in Proposition 9.5. The checked dual tail
identity and the finite weighted sum for the dual polynomial give a common
spectral pairing for the two orientations of each physical link. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Polynomial
open scoped BigOperators

namespace KM.SpectralEvolution
open CoherentSpectralMass (spectralMeasure)
open ConcreteSpectralTails (testFunction)
open HalfLineChambers
open LinkIntertwining (orderLink)
open UpIntertwining (upperLink)
open NaturalSpectralExpansion (coefficient)

/-- The common original/dual spectral pairing for a physical link entry.
The first site indexes an original polynomial and the second a dual one. -/
def crossPairing (R : Rates) (w : Measure ℝ) (t : ℝ) (p : Polynomial ℝ)
    (i j : ℕ) : ℝ :=
  ∫ x, (Q R false i).eval x * (Q R true j).eval x * testFunction t p x ∂w

private theorem spectralEntry_eq_coefficient (R : Rates) (dual : Bool)
    (w : Measure ℝ) (t : ℝ) (p : Polynomial ℝ) (i k : ℕ) :
    spectralEntry R dual w (testFunction t p) i k =
      coefficient R w dual (testFunction t (Q R dual i * p)) k := by
  rw [spectralEntry, coefficient, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [testFunction, eval_mul]
    ring

/-- The virtual original column is identically one after summation when
the multiplier equals one at zero. -/
theorem original_virtualColumn_hasSum {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (i : ℕ) :
    HasSum (fun k => spectralEntry R false w (testFunction t p) i k) (p.eval 0) := by
  simpa only [spectralEntry_eq_coefficient, testFunction, mul_zero, Real.exp_zero, one_mul,
    eval_mul, Q_false_eval_zero hA.1 hL] using
    NaturalSpectralExpansion.original_coefficient_hasSum R hL hA hw t ht (Q R false i * p)

private theorem dualTail_hasSum {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (i j : ℕ) :
    HasSum (fun k => if i ≤ k then spectralEntry R true w (testFunction t p) j k else 0)
      (crossPairing R w t p i j) := by
  let q := Q R true j * p
  have h := BackwardMomentPropagation.hasSum_tail_of_ordered_limit
    (NaturalSpectralExpansion.coefficient_summable R hL hA hw true t ht q) i
    (NaturalSpectralExpansion.dual_ordered_tail R hL hA hw t ht q i)
  have he : (∫ x, (Q R false i).eval x * testFunction t q x ∂w) =
      crossPairing R w t p i j := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simp only [q, testFunction, eval_mul]
      ring
  rw [he] at h
  simpa only [spectralEntry_eq_coefficient, q] using h

private theorem originalPrefix_hasSum {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (i j : ℕ) :
    HasSum (fun k => if k ≤ j then spectralEntry R false w (testFunction t p) i k else 0)
      (crossPairing R w t p i j) := by
  have he : (∑ k ∈ Finset.range (j+1), spectralEntry R false w (testFunction t p) i k) =
      crossPairing R w t p i j := by
    simp only [spectralEntry, activeRates, spectralMeasure, Bool.false_eq_true, ite_false,
      ← integral_const_mul]
    have hi : ∀ k ∈ Finset.range (j+1), Integrable (fun x => weight R k *
        ((Q R false i).eval x * (Q R false k).eval x * testFunction t p x)) w := by
      intro k _
      exact (integrable_entry_exponential_polynomial hA.1 hw false t ht p i k).const_mul _
    rw [← integral_finsetSum _ hi]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    dsimp only
    rw [Q_true_eval_weighted_sum hA.1 hL]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hsum : (∑ k ∈ Finset.range (j+1), if k ≤ j then
      spectralEntry R false w (testFunction t p) i k else 0) = crossPairing R w t p i j := by
    rw [← he]
    exact Finset.sum_congr rfl fun k hk => ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [← hsum]
  apply hasSum_sum_of_ne_finset_zero
  exact fun k hk => ite_eq_right fun hkj => hk (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hkj))

/-- The two physical Same entry sums have a common value, with the
original target weight. The weak order is `target ≤ source`. -/
theorem sameLinkEntry_hasSum {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (i j : ℕ) :
    HasSum (fun k => spectralEntry R true w (testFunction t p) i k *
      orderLink R (natSite R hL k) (natSite R hL j))
        (weight R j * crossPairing R w t p j i) ∧
    HasSum (fun k => orderLink R (natSite R hL i) (natSite R hL k) *
      spectralEntry R false w (testFunction t p) k j)
        (weight R j * crossPairing R w t p j i) := by
  constructor
  · apply ((dualTail_hasSum hL hA hw t ht p j i).mul_left (weight R j)).congr_fun
    intro k
    by_cases hk : j ≤ k <;> simp [orderLink, hk, mul_comm]
  · apply ((originalPrefix_hasSum hL hA hw t ht p j i).mul_left (weight R j)).congr_fun
    intro k
    by_cases hk : k ≤ i
    · simpa only [orderLink, natSite_val, natSite_le_natSite, hk, ite_true, mul_one, activeRates,
        Bool.false_eq_true, ite_false] using
        (spectralEntry_weighted_symmetry R false w (testFunction t p) k j)
    · simp [orderLink, hk]

/-- The two physical Up entry sums have a common value, with the dual
target weight. The weak step is the complement of the source's strict
signed step after adjoining the virtual column. -/
theorem upLinkEntry_hasSum {R : Rates} (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (i j : ℕ) :
    HasSum (fun k => spectralEntry R false w (testFunction t p) i k *
      upperLink R (natSite R hL k) (natSite R hL j))
        (dualWeight R j * crossPairing R w t p i j) ∧
    HasSum (fun k => upperLink R (natSite R hL i) (natSite R hL k) *
      spectralEntry R true w (testFunction t p) k j)
        (dualWeight R j * crossPairing R w t p i j) := by
  constructor
  · apply ((originalPrefix_hasSum hL hA hw t ht p i j).mul_left (dualWeight R j)).congr_fun
    intro k
    by_cases hk : k ≤ j <;> simp [upperLink, hk, mul_comm]
  · apply ((dualTail_hasSum hL hA hw t ht p i j).mul_left (dualWeight R j)).congr_fun
    intro k
    by_cases hk : i ≤ k
    · simpa only [upperLink, natSite_val, natSite_le_natSite, hk, ite_true, mul_one, activeRates,
        dualWeight] using (spectralEntry_weighted_symmetry R true w (testFunction t p) k j)
    · simp [upperLink, hk]

end KM.SpectralEvolution
