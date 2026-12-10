module

public import DetStructures.SpectralMoments.Compact

/-! Finite applications of the negative birth generator to the actual kernel.
The recursive construction avoids an unproved global polynomial basis or an
assumption identifying contour functions with transition probabilities. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.BO

def birthPower (E : Environment) (t : ℝ) : ℕ → ℕ → ℕ → ℂ
  | 0 => fun l x => (birth E t l x : ℂ)
  | i + 1 => fun l x => (E.rate l : ℂ) * (birthPower E t i l x - birthPower E t i (l + 1) x)

theorem p_mul_parameter (E : Environment) (l : ℕ) (u : ℂ) :
    u * p E l u = (E.rate l : ℂ) * (p E l u - p E (l + 1) u) := by
  calc
    _ = -((E.rate l : ℂ) * (p E (l + 1) u - p E l u)) := by rw [p_generator]; ring
    _ = _ := by ring

/-- Every finite generator power has the expected entire spectral transform. -/
theorem birthPower_p_hasSum (E : Environment) (t : ℝ) (ht : 0 ≤ t) (i l : ℕ) (u : ℂ) :
    HasSum (fun x => birthPower E t i l x * p E x u)
      (u ^ i * Complex.exp (-(t : ℂ) * u) * p E l u) := by
  induction i generalizing l with
  | zero => simpa only [birthPower, pow_zero, one_mul] using birth_p_hasSum E t ht l u
  | succ i ih =>
    have hs := ((ih l).sub (ih (l + 1))).mul_left (E.rate l : ℂ)
    convert hs using 1
    · funext x
      simp only [birthPower]
      ring
    · rw [pow_succ]
      calc
        _ = u ^ i * Complex.exp (-(t : ℂ) * u) * (u * p E l u) := by ring
        _ = _ := by rw [p_mul_parameter]; ring

def powerMajorant (E : Environment) (t R : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => fun l x => birth E t l x * SM.pMajorant E R x
  | i + 1 => fun l x => E.rate l * (powerMajorant E t R i l x + powerMajorant E t R i (l + 1) x)

theorem powerMajorant_nonneg (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R : ℝ) (hR : 0 ≤ R)
    (i l x : ℕ) : 0 ≤ powerMajorant E t R i l x := by
  induction i generalizing l with
  | zero => exact mul_nonneg ((birth_countingProbability E t ht l).1 x) (SM.pMajorant_nonneg E R hR x)
  | succ i ih => exact mul_nonneg (E.rate_pos l).le (add_nonneg (ih l) (ih (l + 1)))

theorem powerMajorant_summable (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R : ℝ) (hR : 0 ≤ R)
    (i l : ℕ) : Summable (powerMajorant E t R i l) := by
  induction i generalizing l with
  | zero => exact SM.birth_p_majorant_summable E t ht l R hR
  | succ i ih => exact ((ih l).add (ih (l + 1))).mul_left (E.rate l)

/-- A summable uniform bound for the generator-power transforms on every ball. -/
theorem birthPower_p_norm_le (E : Environment) (t : ℝ) (ht : 0 ≤ t) (R : ℝ) (hR : 0 ≤ R)
    (i l x : ℕ) {u : ℂ} (hu : ‖u‖ ≤ R) :
    ‖birthPower E t i l x * p E x u‖ ≤ powerMajorant E t R i l x := by
  induction i generalizing l with
  | zero => exact (SM.birth_p_uniform_majorant E t ht l R hR).2 x u hu
  | succ i ih =>
    rw [birthPower, powerMajorant, mul_assoc, sub_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (E.rate_pos l)]
    apply mul_le_mul_of_nonneg_left _ (E.rate_pos l).le
    exact (norm_sub_le _ _).trans (add_le_add (ih l) (ih (l + 1)))

end DetStructures.BO
