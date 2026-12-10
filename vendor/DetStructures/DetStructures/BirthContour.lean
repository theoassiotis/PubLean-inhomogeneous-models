module

public import DetStructures.Contour.Series
public import DetStructures.Uniformization

                                                                    
                                                                           
                                                                            
                                                                          
  
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric
open scoped BigOperators
namespace DetStructures

                                                                             
theorem p_eq_contour_rho (E : Environment) (x : ℕ) (w : ℂ) :
    p E x w = Contour.rho E.rate x w := by
  simp [p, Contour.rho, sub_div]

/-- The prescribed circle strictly encloses every rate. -/
def birthRateCircle (E : Environment) : Contour.RateCircle E.rate where
  center := 0
  radius := E.upper + 1
  radius_pos := by linarith [E.upper_pos]
  rate_inside k := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (E.rate_pos k)]
    linarith [E.le_upper k]

private theorem birth_rho_step (E : Environment) (x : ℕ) (w : ℂ) :
    Contour.rho E.rate x w * (1 - w / ((E.upper + 1 : ℝ) : ℂ)) =
      ((1 - E.rate x / (E.upper + 1) : ℝ) : ℂ) * Contour.rho E.rate x w +
      ((E.rate x / (E.upper + 1) : ℝ) : ℂ) * Contour.rho E.rate (x + 1) w := by
  rw [← p_eq_contour_rho, ← p_eq_contour_rho, p_succ]
  have hc : ((E.upper + 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [E.upper_pos])
  push_cast
  field_simp
  ring

/-- The contour transform obeys our literal two-point first-step recursion. -/
theorem birth_contour_step (E : Environment) (C : Contour.RateCircle E.rate)
    (x y : ℕ) (f : ℂ → ℂ) (hf : ContinuousOn f (sphere C.center C.radius)) :
    Contour.kernel E.rate C (fun w => (1 - w / ((E.upper + 1 : ℝ) : ℂ)) * f w) x y =
      ((1 - E.rate x / (E.upper + 1) : ℝ) : ℂ) * Contour.kernel E.rate C f x y +
      ((E.rate x / (E.upper + 1) : ℝ) : ℂ) * Contour.kernel E.rate C f (x + 1) y := by
  let a : ℂ := ((1 - E.rate x / (E.upper + 1) : ℝ) : ℂ)
  let b : ℂ := ((E.rate x / (E.upper + 1) : ℝ) : ℂ)
  have h₀ := Contour.integrand_circleIntegrable E.rate C (E.rate_ne_zero) f x y hf
  have h₁ := Contour.integrand_circleIntegrable E.rate C (E.rate_ne_zero) f (x + 1) y hf
  have h₀a : CircleIntegrable (fun w => a *
      (Contour.rho E.rate x w / Contour.rho E.rate (y + 1) w * f w)) C.center C.radius := by
    simpa only [smul_eq_mul] using h₀.const_fun_smul (a := a)
  have h₁b : CircleIntegrable (fun w => b *
      (Contour.rho E.rate (x + 1) w / Contour.rho E.rate (y + 1) w * f w)) C.center C.radius := by
    simpa only [smul_eq_mul] using h₁.const_fun_smul (a := b)
  have heq : (fun w => Contour.rho E.rate x w / Contour.rho E.rate (y + 1) w *
      ((1 - w / ((E.upper + 1 : ℝ) : ℂ)) * f w)) =
      (fun w => a * (Contour.rho E.rate x w / Contour.rho E.rate (y + 1) w * f w) +
        b * (Contour.rho E.rate (x + 1) w / Contour.rho E.rate (y + 1) w * f w)) := by
    funext w
    calc
      _ = (Contour.rho E.rate x w * (1 - w / ((E.upper + 1 : ℝ) : ℂ))) /
          Contour.rho E.rate (y + 1) w * f w := by ring
      _ = _ := by rw [birth_rho_step]; dsimp [a, b]; ring
  unfold Contour.kernel
  rw [heq, circleIntegral.integral_add h₀a h₁b,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]
  dsimp [a, b]
  ring

                                                                                   
theorem birth_matrixPower_contour (E : Environment) (C : Contour.RateCircle E.rate)
    (n x y : ℕ) :
    (matrixPower (birthStep E) n x y : ℂ) =
      Contour.kernel E.rate C (fun w => (1 - w / ((E.upper + 1 : ℝ) : ℂ)) ^ n) x y := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, Contour.kernel_one E.rate C E.rate_ne_zero, matrixPower, delta]
    split_ifs <;> rfl
  | succ n ih =>
    have hf : ContinuousOn (fun w : ℂ => (1 - w / ((E.upper + 1 : ℝ) : ℂ)) ^ n)
        (sphere C.center C.radius) :=
      (continuousOn_const.sub (continuousOn_id.div_const _)).pow n
    have hp : (fun w : ℂ => (1 - w / ((E.upper + 1 : ℝ) : ℂ)) ^ (n + 1)) =
        (fun w => (1 - w / ((E.upper + 1 : ℝ) : ℂ)) *
          (1 - w / ((E.upper + 1 : ℝ) : ℂ)) ^ n) := by
      funext w
      rw [pow_succ, mul_comm]
    rw [birthStep_matrixPower_succ, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_mul, ih, ih, hp, birth_contour_step E C x y _ hf]

private def birthPoissonWeight (a : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-a) * a ^ n / (n.factorial : ℝ)

private theorem birthPoissonWeight_nonneg (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ birthPoissonWeight a n := by
  unfold birthPoissonWeight
  positivity

/-- The scalar Poisson generating series, with complex arguments. -/
private theorem birthPoisson_power_hasSum (a : ℝ) (z : ℂ) :
    HasSum (fun n => (birthPoissonWeight a n : ℂ) * z ^ n)
      (Complex.exp ((a : ℂ) * (z - 1))) := by
  convert (NormedSpace.expSeries_div_hasSum_exp ((a : ℂ) * z)).mul_left
    (Complex.exp (-(a : ℂ))) using 1
  · ext n
    simp only [birthPoissonWeight, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_natCast, mul_pow]
    ring
  · rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add]
    congr 1
    ring

private theorem birthPoisson_power_summable (a D : ℝ) :
    Summable (fun n => birthPoissonWeight a n * D ^ n) := by
  convert (NormedSpace.expSeries_div_summable (a * D)).mul_left (Real.exp (-a)) using 1
  ext n
  simp only [birthPoissonWeight, mul_pow]
  ring

/-- The spectral contour formula for the actual Poissonized transition mass,
on any positively oriented circle enclosing all spatial rates. -/
theorem birth_eq_contourKernel (E : Environment) (C : Contour.RateCircle E.rate)
    (t : ℝ) (ht : 0 ≤ t) (x y : ℕ) :
    (birth E t x y : ℂ) =
      Contour.kernel E.rate C (fun w => Complex.exp (-(t : ℂ) * w)) x y := by
  let a := (E.upper + 1) * t
  let q (w : ℂ) := Contour.rho E.rate x w / Contour.rho E.rate (y + 1) w
  let b (w : ℂ) := 1 - w / ((E.upper + 1 : ℝ) : ℂ)
  have hq : ContinuousOn q (sphere C.center C.radius) :=
    (Contour.rho_differentiable E.rate x).continuous.continuousOn.div
      (Contour.rho_differentiable E.rate (y + 1)).continuous.continuousOn
      (fun _ hw => C.rho_ne_zero E.rate_ne_zero _ hw)
  obtain ⟨K, hK⟩ := (isCompact_sphere C.center C.radius).exists_bound_of_continuousOn hq
  let A := max K 0
  let D := 1 + (‖C.center‖ + C.radius) / (E.upper + 1)
  have hc : 0 < E.upper + 1 := by linarith [E.upper_pos]
  have ha : 0 ≤ a := mul_nonneg hc.le ht
  have hA : 0 ≤ A := le_max_right _ _
  have hrad : 0 ≤ C.radius := C.radius_pos.le
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hb (w : ℂ) (hw : w ∈ sphere C.center C.radius) : ‖b w‖ ≤ D := by
    have hn : ‖w‖ ≤ ‖C.center‖ + C.radius := by
      have hh := norm_add_le (w - C.center) C.center
      rw [sub_add_cancel, mem_sphere_iff_norm.mp hw] at hh
      linarith
    calc
      ‖b w‖ ≤ ‖(1 : ℂ)‖ + ‖w / ((E.upper + 1 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = 1 + ‖w‖ / (E.upper + 1) := by
        rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      _ ≤ D := add_le_add_right ((div_le_div_iff_of_pos_right hc).mpr hn) 1
  let f (n : ℕ) (w : ℂ) := q w * ((birthPoissonWeight a n : ℂ) * b w ^ n)
  have hf (n : ℕ) : ContinuousOn (f n) (sphere C.center C.radius) :=
    hq.mul (continuousOn_const.mul ((continuousOn_const.sub (continuousOn_id.div_const _)).pow n))
  have hbound (n : ℕ) (w : ℂ) (hw : w ∈ sphere C.center C.radius) :
      ‖f n w‖ ≤ A * (birthPoissonWeight a n * D ^ n) := by
    have hqA : ‖q w‖ ≤ A := (hK w hw).trans (le_max_left _ _)
    have hp := birthPoissonWeight_nonneg a ha n
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
    apply mul_le_mul hqA
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb w hw) n) hp)
      (mul_nonneg hp (pow_nonneg (norm_nonneg _) n)) hA
  have hpoint (w : ℂ) : HasSum (fun n => f n w)
      (q w * Complex.exp (-(t : ℂ) * w)) := by
    have he : (a : ℂ) * (b w - 1) = -(t : ℂ) * w := by
      have hc' : ((E.upper + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      push_cast at hc'
      dsimp only [a, b]
      push_cast
      field_simp [hc']
      ring
    have hh := (birthPoisson_power_hasSum a (b w)).mul_left (q w)
    rw [he] at hh
    exact hh
  have hI := Contour.hasSum_circleIntegral C.radius_pos.le hf
    ((birthPoisson_power_summable a D).mul_left A) hbound (fun w _ => hpoint w)
  let pref : ℂ := -(E.rate y : ℂ)⁻¹ * (2 * Real.pi * I)⁻¹
  have hsum := hI.mul_left pref
  have hterms (n : ℕ) : pref * (∮ w in C(C.center, C.radius), f n w) =
      (birthPoissonWeight a n : ℂ) * (matrixPower (birthStep E) n x y : ℂ) := by
    rw [birth_matrixPower_contour E C]
    change pref * (∮ w in C(C.center, C.radius), q w * ((birthPoissonWeight a n : ℂ) * b w ^ n)) =
      (birthPoissonWeight a n : ℂ) * (pref * ∮ w in C(C.center, C.radius), q w * b w ^ n)
    have heq : (fun w => q w * ((birthPoissonWeight a n : ℂ) * b w ^ n)) =
        (fun w => (birthPoissonWeight a n : ℂ) * (q w * b w ^ n)) := by funext w; ring
    rw [heq, circleIntegral.integral_const_mul]
    ring
  simp only [hterms] at hsum
  have hkR : HasSum (fun n => birthPoissonWeight a n * matrixPower (birthStep E) n x y)
      (birth E t x y) := by
    convert (birth_entry_summable E t ht x y).hasSum.mul_left (Real.exp (-a)) using 1
    · funext n
      dsimp only [birthPoissonWeight, a]
      ring
    · simp only [birth, poissonEvolution, neg_mul]
      rfl
  have hk := Complex.ofRealCLM.hasSum hkR
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul] at hk
  exact hk.unique hsum

                                                                           
                                                                      
theorem birth_contour (E : Environment) (t : ℝ) (ht : 0 ≤ t) (x y : ℕ) :
    (birth E t x y : ℂ) = -(E.rate y : ℂ)⁻¹ *
      contour (E.upper + 1) (fun w => psi E y w * p E x w * Complex.exp (-(t : ℂ) * w)) := by
  rw [birth_eq_contourKernel E (birthRateCircle E) t ht x y]
  unfold Contour.kernel contour
  have heq : (fun w => Contour.rho E.rate x w / Contour.rho E.rate (y + 1) w *
      Complex.exp (-(t : ℂ) * w)) =
      (fun w => psi E y w * p E x w * Complex.exp (-(t : ℂ) * w)) := by
    funext w
    rw [psi_eq_inv_p, p_eq_contour_rho, p_eq_contour_rho]
    ring
  rw [heq]
  change _ * _ * _ = _ * (_ * _)
  rw [mul_assoc]
  rfl

end DetStructures
