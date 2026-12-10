module

public import KM.CoherentFactorContour

/-! The source formulas (97) and (99) give the same correlation
determinants whenever the contour is separated from the factor roots.
The local Cauchy argument does not restrict the definition of (99). -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Polynomial Complex Filter
open scoped BigOperators
namespace KM.CoherentFactorKernel
open BoundedPaths TaylorKernelRemainder HeatRemainderExpansion

theorem normalizedTransfer_eq_entireMoment (E : Environment) (z w : Point)
    (h : z.1.height ≤ w.1.height) :
    transfer E.rates z w =
      entireMoment E z.1.isDual
        (remainder (tildeP E.rates w.1 w.2) (w.1.second-z.1.second)) z.2 := by
  have hpar (l : Level) : WeightedTransferBounds.parity l.height = l.isDual := by
    cases l with
    | original n => simp [WeightedTransferBounds.parity, Level.height, Level.isDual]
    | dual n =>
      simp only [WeightedTransferBounds.parity, Level.height, Level.isDual, decide_eq_true_eq]
      omega
  have hb : (E.rates.birth 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by simpa using (E.positive.birth_nat_pos 0).ne')
  unfold transfer
  rw [PrefixKernelIdentification.natProduct_eq_entireMoment_remainder
    E z.1.height w.1.height z.2 w.2 h,
    hpar, hpar]
  simp only [second_eq_height, Nat.add_sub_add_right]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hb)

private theorem shiftedRemainder_eqOn (R : Rates) (t : ℝ) (p : ℝ[X]) (w : Point)
    {K N : ℕ} (hN : N ≤ K) (hM : w.1.second ≤ K)
    {r : ℝ} (hr : 0 < r) (hF : ∀ u ∈ Metric.closedBall (0 : ℂ) r, multiplier t p u ≠ 0) :
    Set.EqOn
      (remainder (fun u => u^(K-w.1.second) * multiplier t p u * localTruncation R t p w u) (K-N))
      (fun u => remainder (fun v => v^(K-w.1.second) * tildeP R w.1 w.2 v) (K-N) u -
        u^N * multiplier t p u * remainder (quotient R t p w) w.1.second u)
      (Metric.closedBall 0 r) := by
  let F := multiplier t p
  let G := tildeP R w.1 w.2
  let L := quotient R t p w
  let M := w.1.second
  let A (u : ℂ) := u^(K-M) * G u
  let C (u : ℂ) := F u * remainder L M u
  have hL := differentiableOn_quotient R t p w hF
  have hC : DifferentiableOn ℂ C (Metric.closedBall (0 : ℂ) r) :=
    (differentiable_multiplier t p).differentiableOn.mul
      (LocalTaylorContour.differentiableOn_remainder hL hr M)
  have hA : Differentiable ℂ A := (differentiable_id.pow _).mul (differentiable_tildeP R w)
  have hB : DifferentiableOn ℂ (fun u => u^K * C u) (Metric.closedBall (0 : ℂ) r) :=
    (differentiable_id.pow _).differentiableOn.mul hC
  have hshift : Set.EqOn (fun u => u^(K-M) * F u * localTruncation R t p w u)
      (fun u => A u - u^K * C u) (Metric.closedBall (0 : ℂ) r) := by
    intro u hu
    have hLg : F u * L u = G u := by
      change F u * (G u / F u) = G u
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hF u hu)]
    have hd : localTruncation R t p w u = L u - u^M * remainder L M u := by
      have h := remainder_decomposition L M u
      change L u = localTruncation R t p w u + u^M * remainder L M u at h
      rw [h]
      ring
    change u^(K-M) * F u * localTruncation R t p w u = u^(K-M) * G u - u^K * C u
    have hp : u^K = u^(K-M) * u^M := by rw [← pow_add, Nat.sub_add_cancel hM]
    rw [hd, ← hLg, hp]
    unfold C
    ring
  intro u hu
  rw [LocalTaylorContour.remainder_eqOn hr hshift (K-N) hu,
    LocalTaylorContour.remainder_sub hA.differentiableOn hB hr (K-N) hu]
  change remainder A (K-N) u - remainder (fun v => v^K * C v) (K-N) u = _
  rw [LocalTaylorContour.remainder_pow_mul_of_le hC hr K (K-N) (by omega) hu]
  simp only [show K-(K-N)=N by omega]
  dsimp only [A, C, F, G, M, L]
  ring

theorem positivePart_eq_separated (E : Environment) (t : ℝ) (p : ℝ[X])
    (z w : Point) (K : ℕ) (hN : z.1.second ≤ K) (hM : w.1.second ≤ K)
    {r : ℝ} (hs : SeparatedRadius (BoundedSpectralMeasure.measure E) t p r) :
    (∑ k ∈ Finset.Icc 1 w.1.second,
      rowMoment E.rates (BoundedSpectralMeasure.measure E) z (rowFactor t p z.1.second k) *
        localCoeff E.rates t p w (w.1.second-k)) =
      entireMoment E z.1.isDual
        (remainder (fun u => u^(K-w.1.second) * tildeP E.rates w.1 w.2 u) (K-z.1.second)) z.2 -
        rowMoment E.rates (BoundedSpectralMeasure.measure E) z
          (fun u => u^z.1.second * multiplier t p u *
            remainder (quotient E.rates t p w) w.1.second u) := by
  let A := remainder (fun u => u^(K-w.1.second) * tildeP E.rates w.1 w.2 u) (K-z.1.second)
  let B := remainder (fun u => u^(K-w.1.second) * multiplier t p u *
    localTruncation E.rates t p w u) (K-z.1.second)
  let C (u : ℂ) := u^z.1.second * multiplier t p u *
    remainder (quotient E.rates t p w) w.1.second u
  have hA : Continuous A := (differentiable_remainder
    ((differentiable_id.pow _).mul (differentiable_tildeP E.rates w)) _).continuous
  have hB : Continuous B := (differentiable_remainder
    (((differentiable_id.pow _).mul (differentiable_multiplier t p)).mul
      (differentiable_localTruncation E.rates t p w)) _).continuous
  have hν : GoodRadius (BoundedSpectralMeasure.activeMeasure E z.1.isDual) r := by
    cases z.1
    · exact hs.1
    · exact hs.1.dualSpectralMeasure
  have hc : rowMoment E.rates (BoundedSpectralMeasure.measure E) z C =
      entireMoment E z.1.isDual (fun u => A u - B u) z.2 := by
    rw [rowMoment_eq_entireMoment]
    unfold entireMoment
    congr 1
    apply integral_congr_ae
    filter_upwards [(BoundedSpectralMeasure.activeMeasure E z.1.isDual).support_mem_ae] with x hx
    have hxr : ‖(x : ℂ)‖ ≤ r := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using (hν.2 x hx).le
    have hxc : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hxr
    have heq := shiftedRemainder_eqOn E.rates t p w hN hM hs.1.1 hs.2 hxc
    change B (x : ℂ) = A (x : ℂ) - C (x : ℂ) at heq
    change C (x : ℂ) * _ = (A (x : ℂ) - B (x : ℂ)) * _
    rw [heq]
    ring
  rw [positivePart_eq_shifted E t p z w K hN hM]
  change entireMoment E z.1.isDual B z.2 = entireMoment E z.1.isDual A z.2 -
    rowMoment E.rates (BoundedSpectralMeasure.measure E) z C
  rw [hc, PrefixKernelIdentification.entireMoment_sub _ _ _ _ hA hB]
  ring

/-- Formula (99) with its level signs removed agrees entry by entry
with literal (97) on the separated contour range. -/
theorem finiteKernel_eq_contourKernel (E : Environment) (t : ℝ) (p : ℝ[X])
    (z w : Point) {r : ℝ} (hs : SeparatedRadius (BoundedSpectralMeasure.measure E) t p r) :
    finiteKernel E.rates (BoundedSpectralMeasure.measure E) t p z w =
      contourKernel E.rates (BoundedSpectralMeasure.measure E) t p r z w := by
  rw [contourKernel_eq_remainder E t p z w hs]
  unfold finiteKernel
  by_cases hu : z.1.height < w.1.height
  · have hNM : z.1.second ≤ w.1.second := by simp only [second_eq_height]; omega
    rw [positivePart_eq_separated E t p z w w.1.second hNM le_rfl hs]
    rw [normalizedTransfer_eq_entireMoment E z w hu.le]
    simp only [hu, ite_true, not_le.mpr hu, ite_false, Nat.sub_self, pow_zero, one_mul, add_zero]
    ring
  · have hdown : w.1.height ≤ z.1.height := le_of_not_gt hu
    have hMN : w.1.second ≤ z.1.second := by simp only [second_eq_height]; omega
    rw [positivePart_eq_separated E t p z w z.1.second le_rfl hMN hs]
    simp only [hu, ite_false, hdown, ite_true, Nat.sub_self, remainder_zero, neg_zero, zero_add,
      rowMoment_eq_entireMoment]
    ring

/-- The exact signed (99) and the literal separated (97) have equal
determinants for every finite family of source points. -/
theorem paperFiniteKernel_det_eq_contour (E : Environment) (t : ℝ) (p : ℝ[X])
    {r : ℝ} (hs : SeparatedRadius (BoundedSpectralMeasure.measure E) t p r)
    {k : ℕ} (z : Fin k → Point) :
    (Matrix.of fun i j => paperFiniteKernel E.rates (BoundedSpectralMeasure.measure E) t p (z i) (z j)).det =
      (Matrix.of fun i j => contourKernel E.rates (BoundedSpectralMeasure.measure E) t p r (z i) (z j)).det := by
  rw [paperFiniteKernel_det]
  simp_rw [finiteKernel_eq_contourKernel E t p _ _ hs]

#print axioms finiteKernel_eq_contourKernel
#print axioms paperFiniteKernel_det_eq_contour
end KM.CoherentFactorKernel
