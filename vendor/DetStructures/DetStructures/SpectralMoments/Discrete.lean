module

public import DetStructures.SpectralAlgebra
public import DetStructures.Uniformization

                                                                               
                                                                
                                                     
                                                                       
                                                                    
                                                                              
                                                                       
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.SM

theorem hold_nonneg (E : Environment) (l : ℕ) : 0 ≤ 1 - E.rate l / (E.upper + 1) := by
  have hc : 0 < E.upper + 1 := by linarith [E.upper_pos]
  exact sub_nonneg.mpr ((div_le_one hc).mpr (by linarith [E.le_upper l]))

theorem jump_nonneg (E : Environment) (l : ℕ) : 0 ≤ E.rate l / (E.upper + 1) :=
  div_nonneg (E.rate_pos l).le (by linarith [E.upper_pos])

theorem p_one_step (E : Environment) (l : ℕ) (u : ℂ) :
    ((1 - E.rate l / (E.upper + 1) : ℝ) : ℂ) * p E l u +
      ((E.rate l / (E.upper + 1) : ℝ) : ℂ) * p E (l + 1) u =
        p E l u * (1 - u / ((E.upper + 1 : ℝ) : ℂ)) := by
  have hc : ((E.upper + 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith [E.upper_pos]))
  rw [p_succ]
  push_cast
  push_cast at hc
  field_simp [hc]
  ring

/-- The exact embedded-chain spectral identity for every complex parameter. -/
theorem discrete_p_hasSum (E : Environment) (m l : ℕ) (u : ℂ) :
    HasSum (fun x => (matrixPower (birthStep E) m l x : ℂ) * p E x u)
      (p E l u * (1 - u / ((E.upper + 1 : ℝ) : ℂ)) ^ m) := by
  induction m generalizing l with
  | zero =>
    simpa only [matrixPower, delta, pow_zero, mul_one] using
      (hasSum_ite_eq l (p E l u)).congr_fun (fun x => by
        by_cases hxl : x = l
        · subst x; simp
        · simp [hxl, Ne.symm hxl])
  | succ m ih =>
    have hs := ((ih l).mul_left ((1 - E.rate l / (E.upper + 1) : ℝ) : ℂ)).add
      ((ih (l + 1)).mul_left ((E.rate l / (E.upper + 1) : ℝ) : ℂ))
    convert hs using 1
    · funext x
      rw [birthStep_matrixPower_succ, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
      ring
    · rw [pow_succ]
      calc
        _ = (p E l u * (1 - u / ((E.upper + 1 : ℝ) : ℂ))) *
            (1 - u / ((E.upper + 1 : ℝ) : ℂ)) ^ m := by ring
        _ = _ := by rw [← p_one_step]; ring

/-- A one-step absolute moment bound; the growth constant is uniform in position. -/
theorem p_one_step_norm_bound (E : Environment) (l : ℕ) (u : ℂ) :
    (1 - E.rate l / (E.upper + 1)) * ‖p E l u‖ +
      (E.rate l / (E.upper + 1)) * ‖p E (l + 1) u‖ ≤
        (1 + ‖u‖ / (E.upper + 1)) * ‖p E l u‖ := by
  have hr := E.rate_pos l
  have hc : 0 < E.upper + 1 := by linarith [E.upper_pos]
  have hp : ‖p E (l + 1) u‖ ≤ ‖p E l u‖ * (E.rate l + ‖u‖) / E.rate l := by
    rw [p_succ, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    apply (div_le_div_iff_of_pos_right hr).mpr
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using norm_sub_le (E.rate l : ℂ) u
  calc
    _ ≤ (1 - E.rate l / (E.upper + 1)) * ‖p E l u‖ +
        (E.rate l / (E.upper + 1)) * (‖p E l u‖ * (E.rate l + ‖u‖) / E.rate l) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hp (jump_nonneg E l)) _
    _ = _ := by field_simp; ring

/-- Absolute endpoint summability and a uniform exponential-in-step moment bound. -/
theorem discrete_p_moment_bound (E : Environment) (m l : ℕ) (u : ℂ) :
    Summable (fun x => matrixPower (birthStep E) m l x * ‖p E x u‖) ∧
      (∑' x, matrixPower (birthStep E) m l x * ‖p E x u‖) ≤
        (1 + ‖u‖ / (E.upper + 1)) ^ m * ‖p E l u‖ := by
  induction m generalizing l with
  | zero =>
    have hs : HasSum (fun x => matrixPower (birthStep E) 0 l x * ‖p E x u‖) ‖p E l u‖ := by
      simpa only [matrixPower, delta] using
        (hasSum_ite_eq l ‖p E l u‖).congr_fun (fun x => by
          by_cases hxl : x = l
          · subst x; simp
          · simp [hxl, Ne.symm hxl])
    exact ⟨hs.summable, by simp only [hs.tsum_eq, pow_zero, one_mul]; exact le_rfl⟩
  | succ m ih =>
    let C := 1 + ‖u‖ / (E.upper + 1)
    have hc : 0 < E.upper + 1 := by linarith [E.upper_pos]
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hsum : HasSum (fun x => matrixPower (birthStep E) (m + 1) l x * ‖p E x u‖)
        ((1 - E.rate l / (E.upper + 1)) *
          (∑' x, matrixPower (birthStep E) m l x * ‖p E x u‖) +
        (E.rate l / (E.upper + 1)) *
          (∑' x, matrixPower (birthStep E) m (l + 1) x * ‖p E x u‖)) := by
      convert ((ih l).1.hasSum.mul_left (1 - E.rate l / (E.upper + 1))).add
        ((ih (l + 1)).1.hasSum.mul_left (E.rate l / (E.upper + 1))) using 1
      funext x
      rw [birthStep_matrixPower_succ]
      ring
    refine ⟨hsum.summable, hsum.tsum_eq.trans_le ?_⟩
    calc
      _ ≤ (1 - E.rate l / (E.upper + 1)) * (C ^ m * ‖p E l u‖) +
          (E.rate l / (E.upper + 1)) * (C ^ m * ‖p E (l + 1) u‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (ih l).2 (hold_nonneg E l))
          (mul_le_mul_of_nonneg_left (ih (l + 1)).2 (jump_nonneg E l))
      _ = C ^ m * ((1 - E.rate l / (E.upper + 1)) * ‖p E l u‖ +
          (E.rate l / (E.upper + 1)) * ‖p E (l + 1) u‖) := by ring
      _ ≤ C ^ m * (C * ‖p E l u‖) :=
        mul_le_mul_of_nonneg_left (p_one_step_norm_bound E l u) (pow_nonneg hC m)
      _ = _ := by dsimp only [C]; ring

end DetStructures.SM
