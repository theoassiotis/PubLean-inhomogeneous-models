module

public import KM.PolynomialLemmas

/-! Conditional bounds from the concrete spectral-measure specification in
arXiv:1709.10444v2 §6. Orthogonality and integrability are supplied by
`SpectralMeasureSpec`; no existence of such a measure is claimed. -/
@[expose] public section
noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators
namespace KM

/-- The recurrence, multiplied by Q_n, as a pointwise real identity. -/
theorem x_mul_Q_square {R : Rates} (hR : PositiveRates R)
    (hL : R.lattice = .halfLine) (n : ℕ) (x : ℝ) :
    x * (Q R false n).eval x * (Q R false n).eval x =
      (R.birth n + R.death n) * ((Q R false n).eval x * (Q R false n).eval x) -
        R.birth n * ((Q R false (n + 1)).eval x * (Q R false n).eval x) -
        R.death n * ((Q R false (n - 1)).eval x * (Q R false n).eval x) := by
  cases n with
  | zero =>
    have h := congrArg (fun p : Polynomial ℝ => p.eval x) (Q_false_initial hR hL)
    simp only [eval_mul, eval_C, eval_sub, eval_X] at h
    simp only [Nat.cast_zero, hR.2.2 hL, add_zero, zero_mul, sub_zero, Q_zero, eval_one]
    linear_combination h
  | succ n =>
    have h := congrArg (fun p : Polynomial ℝ => p.eval x) (Q_false_recurrence hR n)
    simp only [eval_mul, eval_C, eval_sub, eval_X] at h
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    have hn : n + 1 + 1 = n + 2 := by omega
    rw [hn]
    linear_combination (Q R false (n + 1)).eval x * h

/-- The x-weighted square is integrable because the recurrence expresses it
as a finite linear combination of products covered by the spectral spec. -/
theorem integrable_x_mul_Q_square {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (n : ℕ) :
    Integrable (fun x => x * (Q R false n).eval x * (Q R false n).eval x) w := by
  have hprod (i j : ℕ) := (hw.2.2 i j).1
  have h := (((hprod n n).const_mul (R.birth n + R.death n)).sub
    ((hprod (n + 1) n).const_mul (R.birth n))).sub
      ((hprod (n - 1) n).const_mul (R.death n))
  exact h.congr (Filter.Eventually.of_forall fun x => (x_mul_Q_square hR hL n x).symm)

/-- Diagonal first moment of the three-term recurrence. -/
theorem weight_mul_integral_x_Q_square {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (n : ℕ) :
    weight R n * (∫ x, x * (Q R false n).eval x * (Q R false n).eval x ∂w) =
      R.birth n + R.death n := by
  have hprod (i j : ℕ) := (hw.2.2 i j).1
  have hint := integral_congr_ae (μ := w)
    (Filter.Eventually.of_forall fun x => x_mul_Q_square hR hL n x)
  have hsub := integral_sub
    (((hprod n n).const_mul (R.birth n + R.death n)).sub
      ((hprod (n + 1) n).const_mul (R.birth n)))
    ((hprod (n - 1) n).const_mul (R.death n))
  have hsub' := integral_sub ((hprod n n).const_mul (R.birth n + R.death n))
    ((hprod (n + 1) n).const_mul (R.birth n))
  simp only [Pi.sub_apply] at hsub hsub'
  rw [hsub, hsub', integral_const_mul, integral_const_mul, integral_const_mul,
    (hw.2.2 n n).2, (hw.2.2 (n + 1) n).2, (hw.2.2 (n - 1) n).2] at hint
  rw [hint]
  cases n with
  | zero => simp [hR.2.2 hL]
  | succ n =>
    simp only [Nat.add_sub_cancel, show n ≠ n + 1 by omega, show n + 1 + 1 ≠ n + 1 by omega,
      ite_true, ite_false, mul_zero, sub_zero]
    have hc := mul_inv_cancel_right₀ (ne_of_gt (hR.weight_nat_pos (n + 1)))
      (R.birth (n + 1 : ℕ) + R.death (n + 1 : ℕ))
    simpa only [Nat.cast_add, Nat.cast_one, mul_comm, mul_left_comm, mul_assoc] using hc

/-- A bounded spectral support forces the original total jump rates to obey
the same upper bound. Only an upper support enclosure is needed. -/
theorem rate_sum_le_of_support_le {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) {M : ℝ}
    (hM : ∀ x ∈ w.support, x ≤ M) (n : ℕ) : R.birth n + R.death n ≤ M := by
  have hq := (hw.2.2 n n).1
  have hi := integral_mono_ae (integrable_x_mul_Q_square hR hL hw n)
    (hq.const_mul M) (by
      filter_upwards [w.support_mem_ae] with x hx
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hM x hx)
        (mul_self_nonneg ((Q R false n).eval x)))
  rw [integral_const_mul, (hw.2.2 n n).2, ite_eq_left rfl] at hi
  have hi' := mul_le_mul_of_nonneg_left hi (le_of_lt (hR.weight_nat_pos n))
  rw [weight_mul_integral_x_Q_square hR hL hw n] at hi'
  have hweight := ne_of_gt (hR.weight_nat_pos n)
  simpa [mul_comm, mul_left_comm, mul_assoc, hweight] using hi'

/-- The original births obey the same spectral enclosure. -/
theorem birth_le_of_support_le {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) {M : ℝ}
    (hM : ∀ x ∈ w.support, x ≤ M) (n : ℕ) : R.birth n ≤ M := by
  have hd : 0 ≤ R.death n := by
    cases n with
    | zero => simp [hR.2.2 hL]
    | succ n => simpa using (hR.death_nat_succ_pos n).le
  linarith [rate_sum_le_of_support_le hR hL hw hM n]

/-- The original deaths obey the same spectral enclosure. -/
theorem death_le_of_support_le {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) {M : ℝ}
    (hM : ∀ x ∈ w.support, x ≤ M) (n : ℕ) : R.death n ≤ M := by
  linarith [rate_sum_le_of_support_le hR hL hw hM n, hR.birth_nat_pos n]

/-- Thus the total dual rate is bounded by twice the spectral upper bound. -/
theorem dual_rate_sum_le_of_support_le {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) {M : ℝ}
    (hM : ∀ x ∈ w.support, x ≤ M) (n : ℕ) :
    R.death ((n : ℤ) + 1) + R.birth n ≤ 2 * M := by
  have hd := death_le_of_support_le hR hL hw hM (n + 1)
  simp only [Nat.cast_add, Nat.cast_one] at hd
  linarith [birth_le_of_support_le hR hL hw hM n]

/-- A probability support enclosed in [0,M] is a particular case. -/
theorem rate_sum_le_of_support_subset_Icc {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) {M : ℝ}
    (hM : w.support ⊆ Set.Icc 0 M) (n : ℕ) : R.birth n + R.death n ≤ M :=
  rate_sum_le_of_support_le hR hL hw (fun _ hx => (hM hx).2) n

/-- Compactness provides a strictly positive common original/dual rate bound.
The concrete spectral measure is an explicit input, not an existence claim. -/
theorem exists_common_rate_bound_of_isCompact_support {R : Rates} {w : Measure ℝ}
    (hR : PositiveRates R) (hL : R.lattice = .halfLine)
    (hw : SpectralMeasureSpec R w) (hc : IsCompact w.support) :
    ∃ c : ℝ, 0 < c ∧
      (∀ n : ℕ, R.birth n + R.death n ≤ c) ∧
      (∀ n : ℕ, R.death ((n : ℤ) + 1) + R.birth n ≤ c) := by
  obtain ⟨M, hM⟩ := hc.bddAbove
  have hM' : ∀ x ∈ w.support, x ≤ M := fun _ hx => hM hx
  have hpos : 0 < M := lt_of_lt_of_le (hR.birth_nat_pos 0)
    (birth_le_of_support_le hR hL hw hM' 0)
  refine ⟨2 * M, by positivity, ?_, ?_⟩
  · intro n
    linarith [rate_sum_le_of_support_le hR hL hw hM' n]
  · exact dual_rate_sum_le_of_support_le hR hL hw hM'

end KM
