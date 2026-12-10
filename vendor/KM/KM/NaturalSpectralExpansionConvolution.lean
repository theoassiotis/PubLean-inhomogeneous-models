module

public import KM.NaturalSpectralExpansion

/-! The literal convolution columns of Lemma 8.1 used in Proposition 8.4,
with nonnegative spectral powers. The original virtual row has the exact
spectral mass at zero. Both countable sums come from absolute summability
of the coefficients and the checked ordered tails, with the actual
killed-dual density retained at zero. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory Polynomial
open scoped Topology BigOperators
namespace KM.NaturalSpectralExpansion
open ConcreteSpectralTails

/-- The source Ψ column of nonnegative degree j, including its parity,
weight, sign of the spectral power and exponential-polynomial multiplier. -/
def powerCoefficient (R : Rates) (w : Measure ℝ) (dual : Bool) (t : ℝ)
    (p : Polynomial ℝ) (j i : ℕ) : ℝ :=
  coefficient R w dual (fun x => (-x)^j * testFunction t p x) i

private theorem testFunction_negPower (t : ℝ) (p : Polynomial ℝ) (j : ℕ) (x : ℝ) :
    testFunction t ((-X)^j * p) x = (-x)^j * testFunction t p x := by
  simp only [testFunction, eval_mul, eval_pow, eval_neg, eval_X]
  ring

theorem powerCoefficient_eq_coefficient (R : Rates) (w : Measure ℝ) (dual : Bool)
    (t : ℝ) (p : Polynomial ℝ) (j i : ℕ) :
    powerCoefficient R w dual t p j i = coefficient R w dual (testFunction t ((-X)^j*p)) i := by
  unfold powerCoefficient
  rw [show testFunction t ((-X)^j*p) = fun x => (-x)^j * testFunction t p x from
    funext (testFunction_negPower t p j)]

/-- The actual Ψ columns are absolutely summable in both parities. -/
theorem powerCoefficient_summable (R : Rates) (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (dual : Bool) (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (j : ℕ) :
    Summable (fun k => powerCoefficient R w dual t p j k) := by
  simpa only [powerCoefficient_eq_coefficient] using
    coefficient_summable R hL hA hw dual t ht ((-X)^j*p)

private theorem hasSum_tail_of_ordered {f : ℕ → ℝ} (hf : Summable f) (i : ℕ) {z : ℝ}
    (hz : Tendsto (fun m => ∑ k ∈ Finset.Ico i m, f k) atTop (𝓝 z)) :
    HasSum (fun k => if i ≤ k then f k else 0) z := by
  let g : ℕ → ℝ := fun k => if i ≤ k then f k else 0
  have hg : Summable g := hf.abs.of_norm_bounded fun k => by
    by_cases hk : i ≤ k <;> simp [g, hk, Real.norm_eq_abs]
  have he (m : ℕ) : (∑ k ∈ Finset.range m, g k) = ∑ k ∈ Finset.Ico i m, f k := by
    simp only [g, ← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
  have hs := hg.hasSum.tendsto_sum_nat
  simp_rw [he] at hs
  exact (tendsto_nhds_unique hs hz) ▸ hg.hasSum

/-- Lemma 8.1(1) on the real nonnegative-power columns. The source φ
is exactly the original weight on the weak half-line order. -/
theorem phi_powerCoefficient_hasSum (R : Rates) (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (j i : ℕ) :
    HasSum (fun k => (if i ≤ k then weight R i else 0) * powerCoefficient R w true t p j k)
      (powerCoefficient R w false t p j i) := by
  let q := (-X)^j*p
  have hs := hasSum_tail_of_ordered (coefficient_summable R hL hA hw true t ht q) i
    (dual_ordered_tail R hL hA hw t ht q i)
  have he : powerCoefficient R w false t p j i = weight R i *
      ∫ x, (Q R false i).eval x * testFunction t q x ∂w := by
    rw [powerCoefficient_eq_coefficient]
    simp only [coefficient, activeRates, Bool.false_eq_true, ite_false, ← integral_const_mul, mul_assoc, q]
  rw [he]
  convert hs.mul_left (weight R i) using 1
  funext k
  by_cases hk : i ≤ k <;> simp [hk, powerCoefficient_eq_coefficient, q]

/-- Lemma 8.1(2) on the real nonnegative-power columns. The strict step
uses the negative dual weight. The density inserts x without dividing by
the spectral coordinate, so this calculation holds at the atom at zero. -/
theorem hatPhi_powerCoefficient_hasSum (R : Rates) (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (j i : ℕ) :
    HasSum (fun k => (if i < k then -dualWeight R i else 0) * powerCoefficient R w false t p (j+1) k)
      (-(R.birth 0) * powerCoefficient R w true t p j i) := by
  let q := (-X)^(j+1)*p
  have hs := hasSum_tail_of_ordered (coefficient_summable R hL hA hw false t ht q) (i+1)
    (original_ordered_tail R hL hA hw t ht q i)
  have hl : testFunction t q 0 = 0 := by
    change testFunction t ((-X)^(j+1)*p) 0 = 0
    rw [testFunction_negPower]
    simp
  have he : -(R.birth 0) * powerCoefficient R w true t p j i = -(dualWeight R i) *
      ∫ x, (Q R true i).eval x * (testFunction t q 0 - testFunction t q x) ∂w := by
    simp only [powerCoefficient, coefficient, activeRates, ite_true, dualWeight]
    rw [integral_dualSpectralMeasure hA.1 hw, ← integral_const_mul, ← integral_const_mul, hl]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp only [q]
    rw [testFunction_negPower, pow_succ]
    have hbirth : R.birth 0 ≠ 0 := by simpa using (hA.1.birth_nat_pos 0).ne'
    field_simp [hbirth]
    ring
  rw [he]
  convert hs.mul_left (-(dualWeight R i)) using 1
  funext k
  by_cases hk : i < k
  · simp [hk, Nat.succ_le_iff.mpr hk, powerCoefficient_eq_coefficient, q]
  · simp [hk, show ¬ i+1 ≤ k by omega]

/-- The original virtual row of the source link is identically one.
Its convolution at power zero is p(0), and all higher powers give zero. -/
theorem virtual_powerCoefficient_hasSum (R : Rates) (hL : R.lattice = .halfLine)
    (hA : AdmissibleRates R) {w : Measure ℝ} (hw : SpectralMeasureSpec R w)
    (t : ℝ) (ht : 0 ≤ t) (p : Polynomial ℝ) (j : ℕ) :
    HasSum (fun k => powerCoefficient R w false t p j k) (if j = 0 then p.eval 0 else 0) := by
  have hs := original_coefficient_hasSum R hL hA hw t ht ((-X)^j*p)
  have he : testFunction t ((-X)^j*p) 0 = if j = 0 then p.eval 0 else 0 := by
    rw [testFunction_negPower]
    cases j <;> simp [testFunction]
  simpa only [powerCoefficient_eq_coefficient, he] using hs

#print axioms powerCoefficient_summable
#print axioms phi_powerCoefficient_hasSum
#print axioms hatPhi_powerCoefficient_hasSum
#print axioms virtual_powerCoefficient_hasSum
end KM.NaturalSpectralExpansion
