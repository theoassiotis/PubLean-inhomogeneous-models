module

public import KM.PolynomialMultiplierGram
public import KM.LocalTaylorContour

/-! Comparison of the explicit inverse Gram with the actual local Taylor
coefficients of the quotient by the multiplier. Only a neighborhood of zero
is used, even if a root lies in the spectral support. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Polynomial Filter
open scoped BigOperators Topology
namespace KM.PolynomialMultiplierTransfers
open SpectralCoefficients CoherentFactorKernel TaylorKernelRemainder

/-- Real convolution of numerator coefficients and the multiplier reciprocal. -/
def quotientCoeff (t : ℝ) (p q : Polynomial ℝ) (j : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (j+1), reciprocalCoeff t p (j-a) * q.coeff a

private def germSeries (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun j => remainder f j 0)

private theorem germSeries_mul {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) r))
    (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) r)) :
    germSeries (fun u => f u * g u) = germSeries f * germSeries g := by
  apply PowerSeries.ext
  intro j
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [germSeries, PowerSeries.coeff_mk]
  have hball := Metric.closedBall_mem_nhds (0 : ℂ) hr
  have hfg : DifferentiableOn ℂ (fun u => f u * g u) (Metric.closedBall (0 : ℂ) r) := hf.mul hg
  rw [LocalTaylorContour.remainder_zero_eq_iteratedDeriv hfg hr j,
    iteratedDeriv_fun_mul (hf.analyticAt hball).contDiffAt (hg.analyticAt hball).contDiffAt,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  have haj : a ≤ j := by have := Finset.mem_range.mp ha; omega
  rw [LocalTaylorContour.remainder_zero_eq_iteratedDeriv hf hr a,
    LocalTaylorContour.remainder_zero_eq_iteratedDeriv hg hr (j-a)]
  have he : (j.choose a : ℂ) * (a.factorial : ℂ) * ((j-a).factorial : ℂ) =
      (j.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial haj
  have hn (m : ℕ) : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp [hn j, hn a, hn (j-a)]
  linear_combination iteratedDeriv a f 0 * iteratedDeriv (j-a) g 0 * he

private theorem germSeries_congr {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : Set.EqOn f g (Metric.closedBall (0 : ℂ) r)) :
    germSeries f = germSeries g := by
  apply PowerSeries.ext
  intro j
  simp only [germSeries, PowerSeries.coeff_mk]
  exact LocalTaylorContour.remainder_eqOn hr h j (Metric.mem_closedBall_self hr.le)

private theorem germSeries_multiplier (t : ℝ) (p : Polynomial ℝ) :
    germSeries (multiplier t p) = PowerSeries.map (algebraMap ℝ ℂ) (multiplierSeries t p) := by
  apply PowerSeries.ext
  intro j
  simp only [germSeries, PowerSeries.coeff_mk, PowerSeries.coeff_map, multiplierSeries_coeff]
  exact remainder_multiplier_zero t p j

private theorem germSeries_polynomial (q : Polynomial ℝ) :
    germSeries (fun u => q.eval₂ (algebraMap ℝ ℂ) u) =
      PowerSeries.map (algebraMap ℝ ℂ) (PowerSeries.mk q.coeff) := by
  apply PowerSeries.ext
  intro j
  have hd : Differentiable ℂ (fun u => q.eval₂ (algebraMap ℝ ℂ) u) := by
    simp_rw [eval₂_eq_eval_map]
    fun_prop
  simp only [germSeries, PowerSeries.coeff_mk, PowerSeries.coeff_map]
  rw [remainder_zero_eq_coefficientContour hd j (show (0 : ℝ) < 1 by norm_num)]
  simpa only [← eval₂_eq_eval_map, coeff_map] using
    contour_polynomial_coeff (q.map (algebraMap ℝ ℂ)) j (show (0 : ℝ) < 1 by norm_num)

private theorem germSeries_quotient (t : ℝ) (p q : Polynomial ℝ) (hp : p.eval 0 ≠ 0) :
    germSeries (fun u => q.eval₂ (algebraMap ℝ ℂ) u / multiplier t p u) =
      PowerSeries.map (algebraMap ℝ ℂ) (PowerSeries.mk q.coeff * (multiplierSeries t p)⁻¹) := by
  let f : ℂ → ℂ := fun u => q.eval₂ (algebraMap ℝ ℂ) u
  let g := multiplier t p
  let F := PowerSeries.map (algebraMap ℝ ℂ)
  let G := multiplierSeries t p
  have hf : Differentiable ℂ f := by
    dsimp [f]
    simp_rw [eval₂_eq_eval_map]
    fun_prop
  have hg : Differentiable ℂ g := differentiable_multiplier t p
  have h0 : g 0 ≠ 0 := by simpa [g] using hp
  obtain ⟨r, hr, hne⟩ := (Metric.nhds_basis_closedBall (x := (0 : ℂ))).mem_iff.mp
    (hg.continuous.continuousAt.eventually_ne h0)
  have hquot : DifferentiableOn ℂ (fun u => f u / g u) (Metric.closedBall 0 r) :=
    hf.differentiableOn.div hg.differentiableOn hne
  have hp' : PowerSeries.constantCoeff G ≠ 0 := by simpa [G] using hp
  have he : germSeries (fun u => f u / g u) * F G = F (PowerSeries.mk q.coeff) := by
    rw [← germSeries_multiplier t p, ← germSeries_polynomial q,
      ← germSeries_mul hr hquot hg.differentiableOn]
    exact germSeries_congr hr fun u hu => div_mul_cancel₀ _ (hne hu)
  change germSeries (fun u => f u / g u) = F (PowerSeries.mk q.coeff * G⁻¹)
  calc
    _ = (germSeries (fun u => f u / g u) * F G) * F G⁻¹ := by
      rw [mul_assoc, ← map_mul, PowerSeries.mul_inv_cancel _ hp', map_one, mul_one]
    _ = _ := by rw [he, map_mul]

/-- The inverse Gram uses exactly the locally defined removable Taylor
coefficients, of every order, without a support-wide root exclusion. -/
theorem quotientCoeff_eq_local (t : ℝ) (p q : Polynomial ℝ) (hp : p.eval 0 ≠ 0)
    (j : ℕ) :
    (quotientCoeff t p q j : ℂ) =
      remainder (fun u => q.eval₂ (algebraMap ℝ ℂ) u / multiplier t p u) j 0 := by
  have h := congrArg (PowerSeries.coeff j) (germSeries_quotient t p q hp)
  simp only [germSeries, PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [h]
  change ((quotientCoeff t p q j : ℝ) : ℂ) =
    ((∑ a ∈ Finset.range (j+1), q.coeff a * PowerSeries.coeff (j-a)
      (multiplierSeries t p)⁻¹ : ℝ) : ℂ)
  simp only [quotientCoeff, reciprocalCoeff, mul_comm (q.coeff _)]

theorem quotientCoeff_eq_source (R : Rates) (t : ℝ) (p : Polynomial ℝ) (hp : p.eval 0 ≠ 0)
    (w : Point) (j : ℕ) :
    (quotientCoeff t p (Q R w.1.isDual w.2) j : ℂ) =
      localCoeff R t p w j := by
  unfold CoherentFactorKernel.localCoeff CoherentFactorKernel.quotient tildeP polyValue
  exact quotientCoeff_eq_local t p (Q R w.1.isDual w.2) hp j

end KM.PolynomialMultiplierTransfers
