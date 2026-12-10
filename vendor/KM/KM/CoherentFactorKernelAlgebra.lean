module

public import KM.CoherentFactorKernel
public import KM.PrefixKernelIdentification

                                                                 
                                                                    
                                                                 
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Polynomial Complex
open scoped BigOperators
namespace KM.CoherentFactorKernel
open BoundedPaths TaylorKernelRemainder TaylorHeatCancellation HeatRemainderExpansion

theorem second_eq_height (l : Level) : l.second = l.height/2+1 := by
  cases l <;> simp only [Level.second, Level.height] <;> omega

private theorem sign_mul (N M k : ℕ) (hk : k ≤ M) :
    (-1 : ℂ)^((N-k)+(k-N)) * (-1 : ℂ)^(M-k) = (-1 : ℂ)^(N+M) := by
  rw [← pow_add]
  conv_lhs => rw [neg_one_pow_eq_pow_mod_two]
  conv_rhs => rw [neg_one_pow_eq_pow_mod_two]
  congr 1
  omega

/-- The signs of the two bases in (99) give a level conjugation.
The normalized transfer has exactly the same conjugation factor. -/
theorem paperFiniteKernel_eq_gauge (R : Rates) (w : Measure ℝ)
    (t : ℝ) (p : ℝ[X]) (z z' : Point) :
    paperFiniteKernel R w t p z z' =
      (-1 : ℂ)^(z.1.second + z'.1.second) * finiteKernel R w t p z z' := by
  unfold paperFiniteKernel finiteKernel
  rw [mul_add, Finset.mul_sum]
  congr 1
  · by_cases h : z.1.height < z'.1.height
    · have hN : z.1.second ≤ z'.1.second := by simp only [second_eq_height]; omega
      have hsign : (-1 : ℂ)^(z'.1.second-z.1.second) =
          (-1 : ℂ)^(z.1.second+z'.1.second) := by
        conv_lhs => rw [neg_one_pow_eq_pow_mod_two]
        conv_rhs => rw [neg_one_pow_eq_pow_mod_two]
        congr 1
        omega
      simp [paperTransfer, h, hsign]
    · simp [h]
  · apply Finset.sum_congr rfl
    intro k hk
    have hh := sign_mul z.1.second z'.1.second k (Finset.mem_Icc.mp hk).2
    unfold signedPsi dualBasis
    calc
      _ = ((-1 : ℂ)^((z.1.second-k)+(k-z.1.second)) *
          (-1 : ℂ)^(z'.1.second-k)) *
          (rowMoment R w z (rowFactor t p z.1.second k) * localCoeff R t p z' (z'.1.second-k)) := by ring
      _ = _ := by rw [hh]

/-- The correlation determinants of the two equivalent formulas agree. -/
theorem paperFiniteKernel_det (R : Rates) (w : Measure ℝ)
    (t : ℝ) (p : ℝ[X]) {k : ℕ} (z : Fin k → Point) :
    (Matrix.of fun i j => paperFiniteKernel R w t p (z i) (z j)).det =
      (Matrix.of fun i j => finiteKernel R w t p (z i) (z j)).det := by
  let g (z : Point) : ℂ := (-1 : ℂ)^z.1.second
  apply KernelGauge.kernel_determinants g (fun _ => pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  intro x y
  rw [paperFiniteKernel_eq_gauge, pow_add]
  have hinv (n : ℕ) : ((-1 : ℂ)^n)⁻¹ = (-1 : ℂ)^n := by
    rcases neg_one_pow_eq_or ℂ n with h | h <;> rw [h] <;> simp
  simp only [g, hinv]
  ring

/-- The source row pairing matches the already checked actual spectral
moment used by the finite-window construction. -/
theorem rowMoment_eq_entireMoment (E : Environment) (z : Point) (f : ℂ → ℂ) :
    rowMoment E.rates (BoundedSpectralMeasure.measure E) z f = entireMoment E z.1.isDual f z.2 := by
  have hpoly (u : ℝ) : polyValue E.rates z.1.isDual z.2 (u : ℂ) =
      (((Q E.rates z.1.isDual z.2).eval u : ℝ) : ℂ) :=
    Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) u
  have hweight (u : ℂ) : barP E.rates z.1 z.2 u =
      (weight (activeRates E.rates z.1.isDual) z.2 : ℂ) * polyValue E.rates z.1.isDual z.2 u := by
    cases z.1 <;> rfl
  have hmeasure :
      rowMeasure E.rates (BoundedSpectralMeasure.measure E) z.1 =
        BoundedSpectralMeasure.activeMeasure E z.1.isDual := by
    cases z.1 <;> rfl
  simp only [rowMoment, entireMoment, hmeasure, hweight, hpoly, mul_assoc, ← integral_const_mul]
  congr 1
  funext u
  ring

/-- Moving all terms of (99) to a common prefix rank gives one entire
remainder of the shifted Taylor polynomial times the multiplier. -/
theorem rowFactor_eq_shifted (t : ℝ) (p : ℝ[X]) {K N k : ℕ}
    (hN : N ≤ K) (hk : k ≤ K) :
    rowFactor t p N k = remainder (fun u => u^(K-k) * multiplier t p u) (K-N) := by
  by_cases h : k ≤ N
  · rw [remainder_pow_mul_of_le (differentiable_multiplier t p) _ _ (by omega)]
    funext u
    simp [rowFactor, h, show K-k-(K-N) = N-k by omega]
  · rw [remainder_pow_mul_of_ge (differentiable_multiplier t p) _ _ (by omega)]
    funext u
    simp [rowFactor, h, show K-N-(K-k) = k-N by omega]

theorem positivePart_eq_shifted (E : Environment) (t : ℝ) (p : ℝ[X])
    (z w : Point) (K : ℕ) (hN : z.1.second ≤ K) (hM : w.1.second ≤ K) :
    (∑ k ∈ Finset.Icc 1 w.1.second,
      rowMoment E.rates (BoundedSpectralMeasure.measure E) z (rowFactor t p z.1.second k) *
        localCoeff E.rates t p w (w.1.second-k)) =
      entireMoment E z.1.isDual
        (remainder (fun u => u^(K-w.1.second) * multiplier t p u *
          localTruncation E.rates t p w u) (K-z.1.second)) z.2 := by
  let M := w.1.second
  let J := K-z.1.second
  let c := localCoeff E.rates t p w
  let f (k : ℕ) (u : ℂ) := c (M-k) * (u^(K-k) * multiplier t p u)
  have hf (k : ℕ) : Differentiable ℂ (f k) := by
    dsimp [f]
    exact ((differentiable_id.pow _).mul (differentiable_multiplier t p)).const_mul _
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 M) :
      rowMoment E.rates (BoundedSpectralMeasure.measure E) z (rowFactor t p z.1.second k) *
          c (M-k) = entireMoment E z.1.isDual (remainder (f k) J) z.2 := by
    have h := (Finset.mem_Icc.mp hk).2.trans hM
    rw [rowMoment_eq_entireMoment, rowFactor_eq_shifted t p hN h]
    rw [show remainder (f k) J = fun u =>
          c (M-k) * remainder (fun v => v^(K-k) * multiplier t p v) J u from
      remainder_const_mul_entire ((differentiable_id.pow _).mul (differentiable_multiplier t p)) _ _]
    rw [PrefixKernelIdentification.entireMoment_const_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← PrefixKernelIdentification.entireMoment_finset_sum _ _ _ _
    (fun k _ => (differentiable_remainder (hf k) J).continuous),
    ← remainder_finset_sum _ _ (fun k _ => hf k)]
  congr 2
  funext u
  have hs : (∑ k ∈ Finset.Icc 1 M, f k u) =
      ∑ r ∈ Finset.range M, c r * (u^(K-(M-r)) * multiplier t p u) := by
    apply Finset.sum_bij (fun k _ => M-k)
    · intro k hk
      exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
    · intro a ha b hb hab
      have := Finset.mem_Icc.mp ha
      have := Finset.mem_Icc.mp hb
      omega
    · intro r hr
      have h := Finset.mem_range.mp hr
      exact ⟨M-r, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro k hk
      have h := (Finset.mem_Icc.mp hk).2
      dsimp [f]
      rw [show M-(M-k)=k by omega]
  rw [hs]
  change (∑ r ∈ Finset.range M, c r * (u^(K-(M-r)) * multiplier t p u)) =
    u^(K-M) * multiplier t p u * ∑ r ∈ Finset.range M, c r * u^r
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have h := Finset.mem_range.mp hr
  rw [show K-(M-r) = (K-M)+r by omega, pow_add]
  ring

end KM.CoherentFactorKernel
