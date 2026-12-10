module

public import DetStructures.SpectralMoments.Discrete

                                                                             
                                                                        
                                                                     
                                                                   
                                                                                
                                                                       
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.SM

def poissonWeight (a : ℝ) (m : ℕ) : ℝ := Real.exp (-a) * a ^ m / (m.factorial : ℝ)

theorem poissonWeight_nonneg (a : ℝ) (ha : 0 ≤ a) (m : ℕ) : 0 ≤ poissonWeight a m := by
  unfold poissonWeight
  positivity

theorem poisson_power_hasSum (a : ℝ) (z : ℂ) :
    HasSum (fun m => (poissonWeight a m : ℂ) * z ^ m) (Complex.exp ((a : ℂ) * (z - 1))) := by
  convert (NormedSpace.expSeries_div_hasSum_exp ((a : ℂ) * z)).mul_left
    (Complex.exp (-(a : ℂ))) using 1
  · ext m
    simp only [poissonWeight, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_natCast, mul_pow]
    ring
  · rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add]
    congr 1
    ring

theorem poisson_power_summable (a C : ℝ) : Summable (fun m => poissonWeight a m * C ^ m) := by
  convert (NormedSpace.expSeries_div_summable (a * C)).mul_left (Real.exp (-a)) using 1
  ext m
  simp only [poissonWeight, mul_pow]
  ring

theorem birth_poisson_hasSum (E : Environment) (t : ℝ) (ht : 0 ≤ t) (l x : ℕ) :
    HasSum (fun m => poissonWeight ((E.upper + 1) * t) m * matrixPower (birthStep E) m l x)
      (birth E t l x) := by
  convert (birth_entry_summable E t ht l x).hasSum.mul_left
    (Real.exp (-((E.upper + 1) * t))) using 1
  · funext m
    unfold poissonWeight
    ring
  · simp only [birth, poissonEvolution, neg_mul]

/-- Absolute convergence of the full Poisson/endpoint double series. -/
theorem poisson_p_absolute (E : Environment) (t : ℝ) (ht : 0 ≤ t) (l : ℕ) (u : ℂ) :
    Summable (fun mx : ℕ × ℕ =>
      ‖(poissonWeight ((E.upper + 1) * t) mx.1 : ℂ) *
        (matrixPower (birthStep E) mx.1 l mx.2 : ℂ) * p E mx.2 u‖) := by
  let a := (E.upper + 1) * t
  let C := 1 + ‖u‖ / (E.upper + 1)
  have hc : 0 < E.upper + 1 := by linarith [E.upper_pos]
  have ha : 0 ≤ a := mul_nonneg hc.le ht
  let f (m x : ℕ) := ‖(poissonWeight a m : ℂ) *
    (matrixPower (birthStep E) m l x : ℂ) * p E x u‖
  have he (m x : ℕ) : f m x = poissonWeight a m *
      (matrixPower (birthStep E) m l x * ‖p E x u‖) := by
    have hm := (matrixPower_countingProbability (birthStep_countingProbability E) m l).1 x
    dsimp only [f]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (poissonWeight_nonneg a ha m), abs_of_nonneg hm]
    ring
  have hrow (m : ℕ) : Summable (f m) := by
    change Summable (fun x => f m x)
    simp only [he]
    exact (discrete_p_moment_bound E m l u).1.mul_left _
  have hbound (m : ℕ) : (∑' x, f m x) ≤ poissonWeight a m * (C ^ m * ‖p E l u‖) := by
    simp only [he, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (discrete_p_moment_bound E m l u).2
      (poissonWeight_nonneg a ha m)
  have hmajor : Summable (fun m => poissonWeight a m * (C ^ m * ‖p E l u‖)) := by
    simpa only [mul_assoc] using (poisson_power_summable a C).mul_right ‖p E l u‖
  have hout : Summable (fun m => ∑' x, f m x) :=
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _)) hbound hmajor
  exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hrow, hout⟩

/-- The absolute endpoint p-moment is finite for every complex parameter. -/
theorem birth_p_moment_summable (E : Environment) (t : ℝ) (ht : 0 ≤ t) (l : ℕ) (u : ℂ) :
    Summable (fun x => birth E t l x * ‖p E x u‖) := by
  have ha : 0 ≤ (E.upper + 1) * t := mul_nonneg (by linarith [E.upper_pos]) ht
  have he (x : ℕ) :
      (∑' m, ‖(poissonWeight ((E.upper + 1) * t) m : ℂ) *
        (matrixPower (birthStep E) m l x : ℂ) * p E x u‖) = birth E t l x * ‖p E x u‖ := by
    have hs := (birth_poisson_hasSum E t ht l x).mul_right ‖p E x u‖
    convert hs.tsum_eq using 1
    apply tsum_congr
    intro m
    have hm := (matrixPower_countingProbability (birthStep_countingProbability E) m l).1 x
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (poissonWeight_nonneg _ ha m), abs_of_nonneg hm]
  have hs := (poisson_p_absolute E t ht l u).prod_symm.prod
  change Summable (fun x => ∑' m, ‖(poissonWeight ((E.upper + 1) * t) m : ℂ) *
    (matrixPower (birthStep E) m l x : ℂ) * p E x u‖) at hs
  simpa only [he] using hs

/-- Absolute summability justifies grouping a double series by its endpoint. -/
theorem hasSum_of_double_series {f : ℕ → ℕ → ℂ} {g : ℕ → ℂ} {a : ℂ}
    (hf : Summable (fun mx : ℕ × ℕ => f mx.1 mx.2))
    (hcol : ∀ x, (∑' m, f m x) = g x)
    (htotal : (∑' m, ∑' x, f m x) = a) : HasSum g a := by
  have hs : Summable g := by
    have hh := hf.prod_symm.prod
    change Summable (fun x => ∑' m, f m x) at hh
    simpa only [hcol] using hh
  apply hs.hasSum_iff.mpr
  calc
    _ = ∑' x, ∑' m, f m x := by simp only [hcol]
    _ = ∑' m, ∑' x, f m x := hf.tsum_comm
    _ = _ := htotal

end DetStructures.SM
namespace DetStructures

/-- Equation (40): the actual transition kernel has the p-polynomial spectral
identity for every complex argument, with the endpoint series genuinely summable. -/
theorem birth_p_hasSum (E : Environment) (t : ℝ) (ht : 0 ≤ t) (l : ℕ) (u : ℂ) :
    HasSum (fun x => (birth E t l x : ℂ) * p E x u)
      (Complex.exp (-(t : ℂ) * u) * p E l u) := by
  let a := (E.upper + 1) * t
  let b := 1 - u / ((E.upper + 1 : ℝ) : ℂ)
  let f (m x : ℕ) := (SM.poissonWeight a m : ℂ) *
    (matrixPower (birthStep E) m l x : ℂ) * p E x u
  have hf : Summable (fun mx : ℕ × ℕ => f mx.1 mx.2) := (SM.poisson_p_absolute E t ht l u).of_norm
  have hrow (m : ℕ) : (∑' x, f m x) =
      (SM.poissonWeight a m : ℂ) * (p E l u * b ^ m) := by
    have hs := (SM.discrete_p_hasSum E m l u).mul_left (SM.poissonWeight a m : ℂ)
    convert hs.tsum_eq using 1
    apply tsum_congr
    intro x
    dsimp only [f]
    ring
  have hcol (x : ℕ) : (∑' m, f m x) = (birth E t l x : ℂ) * p E x u := by
    have hs := (Complex.ofRealCLM.hasSum (SM.birth_poisson_hasSum E t ht l x)).mul_right (p E x u)
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using hs.tsum_eq
  have he : (a : ℂ) * (b - 1) = -(t : ℂ) * u := by
    have hc : ((E.upper + 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith [E.upper_pos]))
    push_cast at hc
    dsimp only [a, b]
    push_cast
    field_simp [hc]
    ring
  have houter : (∑' m, ∑' x, f m x) = Complex.exp (-(t : ℂ) * u) * p E l u := by
    simp only [hrow]
    have hs := (SM.poisson_power_hasSum a b).mul_left (p E l u)
    rw [he] at hs
    calc
      _ = ∑' m, p E l u * ((SM.poissonWeight a m : ℂ) * b ^ m) := by
        apply tsum_congr
        intro m
        ring
      _ = p E l u * Complex.exp (-(t : ℂ) * u) := hs.tsum_eq
      _ = _ := mul_comm _ _
  exact SM.hasSum_of_double_series hf hcol houter

/-- Absolute convergence accompanies the all-complex spectral identity. -/
theorem birth_p_summable_norm (E : Environment) (t : ℝ) (ht : 0 ≤ t) (l : ℕ) (u : ℂ) :
    Summable (fun x => ‖(birth E t l x : ℂ) * p E x u‖) := by
  have hp (x : ℕ) := (birth_countingProbability E t ht l).1 x
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp _)] using
    SM.birth_p_moment_summable E t ht l u

end DetStructures
