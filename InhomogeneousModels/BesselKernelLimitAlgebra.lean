module

public import InhomogeneousModels.BesselKernelLimitIntegral

/-! The exact conjugating factors in (146)--(148). The integer monomial
identity below proves the prefactor cancellation without asymptotic notation. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter Set
namespace InhomogeneousModels
namespace BesselKernelLimit
open BesselRateLimit

def shiftedSite (N : ℕ) (x : ℤ) : ℕ := ((N : ℤ) + x).toNat

def ratePrefix (a : Rates) (m : ℕ) : ℂ := ∏ k ∈ Finset.range m, (a.atSite k : ℂ)

def conjugatingWeight (a : Rates) (ζ : ℝ) (N : ℕ) (x : ℤ) : ℂ :=
  ((N : ℂ) / (ζ : ℂ)) ^ shiftedSite N x / ratePrefix a (shiftedSite N x)

theorem ratePrefix_ne_zero (a : Rates) (m : ℕ) : ratePrefix a m ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  exact_mod_cast (a.atSite_pos k).ne'

theorem ratePrefix_succ (a : Rates) (m : ℕ) :
    ratePrefix a (m + 1) = ratePrefix a m * (a.atSite m : ℂ) := by
  exact Finset.prod_range_succ _ _

theorem shiftedSite_cast {N : ℕ} {x : ℤ} (hx : 0 ≤ (N : ℤ) + x) :
    (shiftedSite N x : ℤ) = (N : ℤ) + x := Int.toNat_of_nonneg hx

theorem shiftedSite_succ {N : ℕ} {x : ℤ} (hx : 0 ≤ (N : ℤ) + x) :
    shiftedSite N (x + 1) = shiftedSite N x + 1 := by
  unfold shiftedSite
  omega

/-- Exact rescaled characteristic polynomial for arbitrary integer offsets. -/
theorem rescaled_p_prefix (a : Rates) (ζ : ℝ) (hζ : ζ ≠ 0) {N : ℕ} (hN : N ≠ 0)
    (d : ℤ) {v : ℂ} (hv : v ≠ 0) :
    p a (shiftedSite N d) (1 - (N : ℂ) / ((ζ : ℂ) * v)) =
      ((((N : ℂ) / (ζ : ℂ)) / v) ^ shiftedSite N d / ratePrefix a (shiftedSite N d)) *
        prefixProduct a ζ N d v := by
  have h := rescaled_shortProduct a ζ hζ hN 0 (shiftedSite N d) hv
  simpa only [p, ratePrefix, prefixProduct, shiftedSite, Nat.zero_add, div_mul_eq_div_div] using h

private theorem monomial_cancellation (n x y : ℤ) {q z v A B ax Px Py : ℂ}
    (hq : q ≠ 0) (hz : z ≠ 0) (hv : v ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (ha : ax ≠ 0) (hP : Px ≠ 0) :
    ((q ^ (n + x) / A) / (q ^ (n + y) / B)) * ax⁻¹ *
      (((q / v) ^ (n + y) / B * Py) / ((q / z) ^ (n + x + 1) / (A * ax) * Px)) *
      (v ^ (n - 1) / z ^ (n + 1)) * q = z ^ x / v ^ (y + 1) * (Py / Px) := by
  have hq' (k : ℤ) : q ^ k ≠ 0 := zpow_ne_zero k hq
  have hz' (k : ℤ) : z ^ k ≠ 0 := zpow_ne_zero k hz
  have hv' (k : ℤ) : v ^ k ≠ 0 := zpow_ne_zero k hv
  simp only [div_zpow, zpow_add₀ hq, zpow_add₀ hz, zpow_add₀ hv,
    zpow_sub₀ hv, zpow_one]
  field_simp

/-- The literal rescaled density before removal of the conjugating rate and
power factors; this is the expression displayed immediately before (146). -/
def rawRescaledDensity (a : Rates) (ζ : ℝ) (N : ℕ) (x y : ℤ) (zv : ℂ × ℂ) : ℂ :=
  (a.atSite (shiftedSite N x) : ℂ)⁻¹ *
    (p a (shiftedSite N y) (1 - (N : ℂ) / ((ζ : ℂ) * zv.2)) /
      p a (shiftedSite N x + 1) (1 - (N : ℂ) / ((ζ : ℂ) * zv.1))) *
    Complex.exp (zv.1⁻¹ - zv.2⁻¹) * (zv.2 ^ (N - 1) / zv.1 ^ (N + 1)) *
    binomialRatio ζ N zv / (zv.2 - zv.1) * ((N : ℂ) / (ζ : ℂ))

/-- Exact prefactor cancellation in (146)--(148), valid for every fixed
integer pair once the centered sites are nonnegative. -/
theorem gauged_rawRescaledDensity_eq (a : Rates) (ζ : ℝ) (hζ : ζ ≠ 0) {N : ℕ}
    (hN : 0 < N) (x y : ℤ) (hx : 0 ≤ (N : ℤ) + x) (hy : 0 ≤ (N : ℤ) + y)
    (hsmall : 2 * (2 * coefficientBound a ζ) ≤ (N : ℝ))
    {zv : ℂ × ℂ} (hzv : zv ∈ kernelTrace) :
    (conjugatingWeight a ζ N x / conjugatingWeight a ζ N y) * rawRescaledDensity a ζ N x y zv =
      prelimitDensity a ζ N x y zv := by
  obtain ⟨hz, hv, hd⟩ := kernelTrace_ne_zero hzv
  have hz2 : ‖zv.1‖ ≤ (2 : ℝ) := by linarith [(kernelTrace_norms hzv).1]
  have hP : prefixProduct a ζ N (x + 1) zv.1 ≠ 0 :=
    shortProduct_ne_zero a ζ hN (by norm_num) hsmall hz2 _ _
  have hq : (N : ℂ) / (ζ : ℂ) ≠ 0 := div_ne_zero (by exact_mod_cast hN.ne') (by exact_mod_cast hζ)
  have hax : (a.atSite (shiftedSite N x) : ℂ) ≠ 0 := by exact_mod_cast (a.atSite_pos _).ne'
  have hpv := rescaled_p_prefix a ζ hζ hN.ne' y hv
  have hpz := rescaled_p_prefix a ζ hζ hN.ne' (x + 1) hz
  rw [shiftedSite_succ hx, ratePrefix_succ] at hpz
  have hxpow : ((N : ℂ) / (ζ : ℂ)) ^ shiftedSite N x = ((N : ℂ) / (ζ : ℂ)) ^ ((N : ℤ) + x) := by
    rw [← zpow_natCast, shiftedSite_cast hx]
  have hypow : ((N : ℂ) / (ζ : ℂ)) ^ shiftedSite N y = ((N : ℂ) / (ζ : ℂ)) ^ ((N : ℤ) + y) := by
    rw [← zpow_natCast, shiftedSite_cast hy]
  have hpvpow : (((N : ℂ) / (ζ : ℂ)) / zv.2) ^ shiftedSite N y =
      (((N : ℂ) / (ζ : ℂ)) / zv.2) ^ ((N : ℤ) + y) := by rw [← zpow_natCast, shiftedSite_cast hy]
  have hpzpow : (((N : ℂ) / (ζ : ℂ)) / zv.1) ^ (shiftedSite N x + 1) =
      (((N : ℂ) / (ζ : ℂ)) / zv.1) ^ ((N : ℤ) + x + 1) := by
    rw [← zpow_natCast, Nat.cast_add, Nat.cast_one, shiftedSite_cast hx]
  have hvm : zv.2 ^ (N - 1) = zv.2 ^ ((N : ℤ) - 1) := by
    rw [← zpow_natCast]
    congr 1
    omega
  have hzp : zv.1 ^ (N + 1) = zv.1 ^ ((N : ℤ) + 1) := by
    rw [← zpow_natCast, Nat.cast_add, Nat.cast_one]
  have halg := monomial_cancellation (N : ℤ) x y
    (A := ratePrefix a (shiftedSite N x)) (B := ratePrefix a (shiftedSite N y))
    (Py := prefixProduct a ζ N y zv.2) hq hz hv
    (ratePrefix_ne_zero a (shiftedSite N x)) (ratePrefix_ne_zero a (shiftedSite N y)) hax hP
  unfold rawRescaledDensity conjugatingWeight prelimitDensity fixedFactor prefixRatio
  rw [hpv, hpz, hxpow, hypow, hpvpow, hpzpow, hvm, hzp]
  linear_combination halg * (Complex.exp (zv.1⁻¹ - zv.2⁻¹) * binomialRatio ζ N zv / (zv.2 - zv.1))

end BesselKernelLimit
end InhomogeneousModels
