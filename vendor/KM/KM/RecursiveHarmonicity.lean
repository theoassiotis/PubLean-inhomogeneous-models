module

public import KM.RecursiveHarmonic

/-! Harmonicity of the actual recursive interlacing sums, source §2.3
(26),(27), in the bounded half-line case. Identification with the corrected
§7 polynomials is a separate result. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal
namespace KM.RecursiveHarmonic

/-- Tonelli transfers a harmonic function through a positive intertwining.
No summability is assumed: all sums here are in `ℝ≥0∞`. -/
theorem intertwining_harmonic {α β : Type*}
    (P : α → α → ℝ≥0∞) (Q : β → β → ℝ≥0∞)
    (L : α → β → ℝ≥0∞) (h : β → ℝ≥0∞)
    (hI : ∀ x z, (∑' y, P x y * L y z) = ∑' w, L x w * Q w z)
    (hQ : ∀ w, (∑' z, Q w z * h z) = h w) (x : α) :
    (∑' y, P x y * (∑' z, L y z * h z)) = ∑' z, L x z * h z := by
  simp_rw [← ENNReal.tsum_mul_left, ← mul_assoc]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_right, hI, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left, hQ]

theorem ofReal_original_succ (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 2)) :
    ENNReal.ofReal (original R hL (n + 1) x) =
      ∑' y, ENNReal.ofReal (linkUp R x y) * ENNReal.ofReal (dual R hL n y) := by
  rw [original_succ, ENNReal.ofReal_tsum_of_nonneg
    (fun y => mul_nonneg (UpIntertwining.linkUp_nonneg R hR x y)
      ((positive hR hL n).2 y).le) (up_summable hL x _)]
  apply tsum_congr
  intro y
  exact ENNReal.ofReal_mul (UpIntertwining.linkUp_nonneg R hR x y)

theorem ofReal_dual (R : Rates) (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : Chamber R.lattice (n + 1)) :
    ENNReal.ofReal (dual R hL n x) =
      ∑' y, ENNReal.ofReal (linkSame R x y) * ENNReal.ofReal (original R hL n y) := by
  rw [dual_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun y => mul_nonneg (LinkIntertwining.linkSame_nonneg R hR x y)
      ((positive hR hL n).1 y).le) (same_summable hL x _)]
  apply tsum_congr
  intro y
  exact ENNReal.ofReal_mul (LinkIntertwining.linkSame_nonneg R hR x y)

theorem bounded_original_zero_harmonic (E : BoundedPaths.Environment)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber E.rates.lattice 1) :
    (∑' y, ENNReal.ofReal (kmDet E.rates false t x y) *
      ENNReal.ofReal (original E.rates E.halfLine 0 y)) =
      ENNReal.ofReal (original E.rates E.halfLine 0 x) := by
  simp only [original_zero, ENNReal.ofReal_one, mul_one]
  rw [← (LinkIntertwining.oneEquiv E.rates.lattice).tsum_eq]
  simp_rw [LinkIntertwining.ofReal_kmDet_one E.rates
    (FiniteBoxComparison.transition_finite E) false t ht]
  exact LinkIntertwining.bounded_original_mass_sum E t ht (x.val 0)

/-- Both actual recursive functions are harmonic for the bounded half-line
KM determinants. The only environment inputs are the explicit bounded rates. -/
theorem bounded_harmonic (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ x : Chamber E.rates.lattice (n + 1),
      (∑' y, ENNReal.ofReal (kmDet E.rates false t x y) *
        ENNReal.ofReal (original E.rates E.halfLine n y)) =
        ENNReal.ofReal (original E.rates E.halfLine n x)) ∧
    (∀ x : Chamber E.rates.lattice (n + 1),
      (∑' y, ENNReal.ofReal (kmDet E.rates true t x y) *
        ENNReal.ofReal (dual E.rates E.halfLine n y)) =
        ENNReal.ofReal (dual E.rates E.halfLine n x)) := by
  have hI := UpIntertwining.bounded_intertwinings E
  have hsame (n : ℕ)
      (ho : ∀ x : Chamber E.rates.lattice (n + 1),
        (∑' y, ENNReal.ofReal (kmDet E.rates false t x y) *
          ENNReal.ofReal (original E.rates E.halfLine n y)) =
          ENNReal.ofReal (original E.rates E.halfLine n x)) :
      ∀ x : Chamber E.rates.lattice (n + 1),
        (∑' y, ENNReal.ofReal (kmDet E.rates true t x y) *
          ENNReal.ofReal (dual E.rates E.halfLine n y)) =
          ENNReal.ofReal (dual E.rates E.halfLine n x) := by
    intro x
    simp_rw [ofReal_dual E.rates E.positive E.halfLine n]
    exact intertwining_harmonic _ _ _ _ (hI.2 (n + 1) t ht) ho x
  induction n with
  | zero =>
    have ho := bounded_original_zero_harmonic E t ht
    exact ⟨ho, hsame 0 ho⟩
  | succ n ih =>
    have ho : ∀ x : Chamber E.rates.lattice (n + 2),
        (∑' y, ENNReal.ofReal (kmDet E.rates false t x y) *
          ENNReal.ofReal (original E.rates E.halfLine (n + 1) y)) =
          ENNReal.ofReal (original E.rates E.halfLine (n + 1) x) := by
      intro x
      simp_rw [ofReal_original_succ E.rates E.positive E.halfLine n]
      exact intertwining_harmonic _ _ _ _ (hI.1 (n + 1) t ht) ih.2 x
    exact ⟨ho, hsame (n + 1) ho⟩

/-- Original recursive harmonicity, separated for downstream Doob kernels. -/
theorem bounded_original_harmonic (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber E.rates.lattice (n + 1)) :
    (∑' y, ENNReal.ofReal (kmDet E.rates false t x y) *
      ENNReal.ofReal (original E.rates E.halfLine n y)) =
      ENNReal.ofReal (original E.rates E.halfLine n x) :=
  (bounded_harmonic E n t ht).1 x

/-- Dual recursive harmonicity, separated for downstream Doob kernels. -/
theorem bounded_dual_harmonic (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber E.rates.lattice (n + 1)) :
    (∑' y, ENNReal.ofReal (kmDet E.rates true t x y) *
      ENNReal.ofReal (dual E.rates E.halfLine n y)) =
      ENNReal.ofReal (dual E.rates E.halfLine n x) :=
  (bounded_harmonic E n t ht).2 x

/-- A finite ENNReal sum of nonnegative real terms gives a genuine real
`HasSum`, rather than an unjustified real `tsum`. -/
theorem hasSum_of_ofReal_tsum {α : Type*} (f : α → ℝ) (a : ℝ)
    (hf : ∀ i, 0 ≤ f i) (ha : 0 ≤ a)
    (he : (∑' i, ENNReal.ofReal (f i)) = ENNReal.ofReal a) : HasSum f a := by
  have hs : Summable f := by
    have hs' := ENNReal.summable_toReal (f := fun i => ENNReal.ofReal (f i))
      (by rw [he]; exact ENNReal.ofReal_ne_top)
    simpa only [ENNReal.toReal_ofReal (hf _)] using hs'
  apply hs.hasSum_iff.mpr
  apply (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf) ha).mp
  rw [ENNReal.ofReal_tsum_of_nonneg hf hs]
  exact he

/-- Finite real harmonic sum for the original killed KM determinant. -/
theorem bounded_original_hasSum (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber E.rates.lattice (n + 1)) :
    HasSum (fun y => kmDet E.rates false t x y * original E.rates E.halfLine n y)
      (original E.rates E.halfLine n x) := by
  apply hasSum_of_ofReal_tsum _ _
    (fun y => mul_nonneg (LinkIntertwining.bounded_kmDet_nonneg E false (n + 1) t ht x y)
      ((positive E.positive E.halfLine n).1 y).le)
    ((positive E.positive E.halfLine n).1 x).le
  simp_rw [ENNReal.ofReal_mul (LinkIntertwining.bounded_kmDet_nonneg E false (n + 1) t ht x _)]
  exact bounded_original_harmonic E n t ht x

/-- Finite real harmonic sum for the dual killed KM determinant. -/
theorem bounded_dual_hasSum (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber E.rates.lattice (n + 1)) :
    HasSum (fun y => kmDet E.rates true t x y * dual E.rates E.halfLine n y)
      (dual E.rates E.halfLine n x) := by
  apply hasSum_of_ofReal_tsum _ _
    (fun y => mul_nonneg (LinkIntertwining.bounded_kmDet_nonneg E true (n + 1) t ht x y)
      ((positive E.positive E.halfLine n).2 y).le)
    ((positive E.positive E.halfLine n).2 x).le
  simp_rw [ENNReal.ofReal_mul (LinkIntertwining.bounded_kmDet_nonneg E true (n + 1) t ht x _)]
  exact bounded_dual_harmonic E n t ht x

/-- The original identity also holds for the independently defined killed
mass, using the checked bounded Karlin--McGregor identification. -/
theorem bounded_killed_original_harmonic (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber E.rates.lattice (n + 1)) :
    (∑' y, killedMass E.rates false t x y *
      ENNReal.ofReal (original E.rates E.halfLine n y)) =
      ENNReal.ofReal (original E.rates E.halfLine n x) := by
  convert bounded_original_harmonic E n t ht x using 1
  apply tsum_congr
  intro y
  rw [(BoundedKarlinMcGregor.killedKMIdentity E false (n + 1) t ht x y).2]

/-- Dual counterpart, including absorption at the half-line cemetery. -/
theorem bounded_killed_dual_harmonic (E : BoundedPaths.Environment) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (x : Chamber E.rates.lattice (n + 1)) :
    (∑' y, killedMass E.rates true t x y *
      ENNReal.ofReal (dual E.rates E.halfLine n y)) =
      ENNReal.ofReal (dual E.rates E.halfLine n x) := by
  convert bounded_dual_harmonic E n t ht x using 1
  apply tsum_congr
  intro y
  rw [(BoundedKarlinMcGregor.killedKMIdentity E true (n + 1) t ht x y).2]

#print axioms intertwining_harmonic
#print axioms bounded_harmonic
#print axioms bounded_original_hasSum
#print axioms bounded_dual_hasSum
#print axioms bounded_killed_original_harmonic
#print axioms bounded_killed_dual_harmonic

end KM.RecursiveHarmonic
