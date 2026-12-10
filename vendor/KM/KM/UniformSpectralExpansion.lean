module

public import KM.BoundedSpectralMeasure
public import KM.PolynomialBounds
public import Mathlib.Analysis.Normed.Group.FunctionSeries

                                                                         
                                                                              
                                                                        
                                                                    

                                                                            
                                                                          
                                                                          
                                                                          
                                                                           
                                                                       
                                                                           
                                                     
@[expose] public section
noncomputable section
open MeasureTheory Filter Polynomial
open scoped BigOperators Topology
namespace KM.UniformSpectralExpansion
open BoundedPaths SpectralTransition FiniteBoxComparison

private theorem q_neg_nonneg (E : Environment) (dual : Bool) (x : BoundedPaths.State)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ q E.rates dual x (-r) := by
  cases x with
  | none => exact le_rfl
  | some n => exact (PolynomialBounds.Q_neg_eval_pos E.positive E.halfLine dual n hr).le

private theorem holdingAction_const_mul (E : Environment) (dual : Bool) (x : BoundedPaths.State)
    (a : ℝ) (f : BoundedPaths.State → ℝ) :
    holdingAction E dual x (fun y => a * f y) = a * holdingAction E dual x f := by
  cases x with
  | none => rfl
  | some n => simp only [holdingAction]; ring

/-- Every discrete holding-matrix power has the exact nonnegative polynomial
moment. Product summability is proved inductively, using the finite holding
action; the cemetery value is zero for either parity. -/
theorem matrixPower_q_neg_hasSum (E : Environment) (dual : Bool) (n : ℕ)
    (x : BoundedPaths.State) {r : ℝ} (hr : 0 ≤ r) :
    HasSum (fun y : BoundedPaths.State => DetStructures.matrixPower (holding E dual) n x y *
      q E.rates dual y (-r)) ((1 + r / E.clock) ^ n * q E.rates dual x (-r)) := by
  induction n generalizing x with
  | zero =>
    convert hasSum_ite_eq' x (q E.rates dual x (-r)) using 1
    ext y
    by_cases h : x = y <;> simp [DetStructures.matrixPower, DetStructures.delta, h]
    all_goals simp
  | succ n ih =>
    let F : BoundedPaths.State × BoundedPaths.State → ℝ := fun ab => holding E dual x ab.1 *
      DetStructures.matrixPower (holding E dual) n ab.1 ab.2 * q E.rates dual ab.2 (-r)
    have hrow (a : BoundedPaths.State) : Summable (fun b => F (a,b)) := by
      simpa only [F, mul_assoc] using (ih a).summable.mul_left (holding E dual x a)
    have hsum (a : BoundedPaths.State) : (∑' b, F (a,b)) = holding E dual x a *
        ((1 + r / E.clock)^n * q E.rates dual a (-r)) := by
      simp only [F, mul_assoc, tsum_mul_left, (ih a).tsum_eq]
    have houter := holdingAction_hasSum E dual x
      (fun a => (1 + r / E.clock)^n * q E.rates dual a (-r))
    have houterValue : holdingAction E dual x
        (fun a => (1 + r / E.clock)^n * q E.rates dual a (-r)) =
          (1 + r / E.clock)^(n+1) * q E.rates dual x (-r) := by
      rw [holdingAction_const_mul, holdingAction_q, pow_succ]
      ring
    rw [houterValue] at houter
    have hsouter : Summable (fun a => ∑' b, F (a,b)) := by
      simp only [hsum]
      exact houter.summable
    have hnonneg (ab : BoundedPaths.State × BoundedPaths.State) : 0 ≤ F ab :=
      mul_nonneg (mul_nonneg (holding_nonneg E dual x ab.1)
        ((DetStructures.matrixPower_countingProbability (holding_countingProbability E dual) n ab.1).1 ab.2))
        (q_neg_nonneg E dual ab.2 hr)
    have hF : Summable F := (summable_prod_of_nonneg hnonneg).2 ⟨hrow, hsouter⟩
    have hterm (b : BoundedPaths.State) :
        DetStructures.matrixPower (holding E dual) (n+1) x b * q E.rates dual b (-r) =
          ∑' a, F (a,b) := by
      rw [DetStructures.matrixPower, ← tsum_mul_right]
    have hs : Summable (fun b => DetStructures.matrixPower (holding E dual) (n+1) x b *
        q E.rates dual b (-r)) := hF.prod_symm.prod.congr (fun b => (hterm b).symm)
    apply hs.hasSum_iff.mpr
    calc
      _ = ∑' b, ∑' a, F (a,b) := tsum_congr hterm
      _ = ∑' a, ∑' b, F (a,b) := hF.tsum_comm
      _ = _ := by simp only [hsum]; exact houter.tsum_eq

/-- Actual Poisson clock coefficient. -/
def poissonCoefficient (E : Environment) (t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(E.clock * t)) * (E.clock * t)^n / (n.factorial : ℝ)

private theorem poissonCoefficient_nonneg (E : Environment) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ poissonCoefficient E t n := by
  unfold poissonCoefficient
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (mul_nonneg E.clock_pos.le ht) _))
    (Nat.cast_nonneg _)

private theorem kernel_eq_tsum_poissonCoefficient (E : Environment) (dual : Bool)
    (t : ℝ) (x y : BoundedPaths.State) :
    BoundedPaths.kernel E dual t x y = ∑' n, poissonCoefficient E t n *
      DetStructures.matrixPower (holding E dual) n x y := by
  rw [BoundedPaths.kernel, DetStructures.poissonEvolution_eq_tsum_weights]
  apply tsum_congr
  intro n
  dsimp [poissonCoefficient]
  ring

private theorem poissonCoefficient_power_hasSum (E : Environment) (t r : ℝ) :
    HasSum (fun n => poissonCoefficient E t n * (1 + r / E.clock)^n) (Real.exp (t * r)) := by
  have he : E.clock * t * (1 + r / E.clock - 1) = t * r := by
    field_simp [E.clock_pos.ne']
    ring
  simpa only [poissonCoefficient, he] using
    poisson_power_hasSum (E.clock * t) (1 + r / E.clock)

/-- Exact nonnegative polynomial moment of the actual Poisson evolution.
Tonelli/product summability is supplied by the power-moment
identities and the scalar Poisson exponential series. -/
theorem kernel_q_neg_hasSum (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (x : BoundedPaths.State) {r : ℝ} (hr : 0 ≤ r) :
    HasSum (fun y : BoundedPaths.State => BoundedPaths.kernel E dual t x y * q E.rates dual y (-r))
      (Real.exp (t * r) * q E.rates dual x (-r)) := by
  let F : ℕ × BoundedPaths.State → ℝ := fun ny => poissonCoefficient E t ny.1 *
    DetStructures.matrixPower (holding E dual) ny.1 x ny.2 * q E.rates dual ny.2 (-r)
  have hrow (n : ℕ) : Summable (fun y => F (n,y)) := by
    simpa only [F, mul_assoc] using
      (matrixPower_q_neg_hasSum E dual n x hr).summable.mul_left (poissonCoefficient E t n)
  have hsum (n : ℕ) : (∑' y, F (n,y)) = poissonCoefficient E t n *
      ((1 + r / E.clock)^n * q E.rates dual x (-r)) := by
    simp only [F, mul_assoc, tsum_mul_left, (matrixPower_q_neg_hasSum E dual n x hr).tsum_eq]
  have houter : HasSum (fun n => poissonCoefficient E t n *
      ((1 + r / E.clock)^n * q E.rates dual x (-r)))
      (Real.exp (t * r) * q E.rates dual x (-r)) := by
    simpa only [mul_assoc] using (poissonCoefficient_power_hasSum E t r).mul_right
      (q E.rates dual x (-r))
  have hsouter : Summable (fun n => ∑' y, F (n,y)) := by
    simp only [hsum]
    exact houter.summable
  have hnonneg (ny : ℕ × BoundedPaths.State) : 0 ≤ F ny :=
    mul_nonneg (mul_nonneg (poissonCoefficient_nonneg E ht ny.1)
      ((DetStructures.matrixPower_countingProbability (holding_countingProbability E dual) ny.1 x).1 ny.2))
      (q_neg_nonneg E dual ny.2 hr)
  have hF : Summable F := (summable_prod_of_nonneg hnonneg).2 ⟨hrow, hsouter⟩
  have hterm (y : BoundedPaths.State) : BoundedPaths.kernel E dual t x y * q E.rates dual y (-r) =
      ∑' n, F (n,y) := by
    rw [kernel_eq_tsum_poissonCoefficient, ← tsum_mul_right]
  have hs : Summable (fun y => BoundedPaths.kernel E dual t x y * q E.rates dual y (-r)) :=
    hF.prod_symm.prod.congr (fun y => (hterm y).symm)
  apply hs.hasSum_iff.mpr
  calc
    _ = ∑' y, ∑' n, F (n,y) := tsum_congr hterm
    _ = ∑' n, ∑' y, F (n,y) := hF.tsum_comm
    _ = _ := by simp only [hsum]; exact houter.tsum_eq

/-- Literal live-site nonnegative polynomial moment of the source transition. -/
theorem transition_Q_neg_hasSum (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (i : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    HasSum (fun k : ℕ => transition E.rates dual t (liveSite E i) (liveSite E k) *
      (Q E.rates dual k).eval (-r)) (Real.exp (t * r) * (Q E.rates dual i).eval (-r)) := by
  have h := kernel_q_neg_hasSum E dual t ht (some i) hr
  have hn (x : BoundedPaths.State) (hx : x ∉ Set.range (some : ℕ → BoundedPaths.State)) :
      BoundedPaths.kernel E dual t (some i) x * q E.rates dual x (-r) = 0 := by
    cases x with
    | none => simp
    | some n => exact False.elim (hx ⟨n,rfl⟩)
  have hlive := ((Option.some_injective ℕ).hasSum_iff hn).2 h
  simpa only [Function.comp_def, q_some, transition_eq_kernel E dual t ht] using hlive

private theorem transition_nonneg (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (i k : ℕ) : 0 ≤ transition E.rates dual t (liveSite E i) (liveSite E k) := by
  rw [transition_eq_kernel E dual t ht]
  exact (BoundedDuality.kernel_countingProbability E dual t ht (some i)).1 (some k)

/-- Absolute summability of the actual complex transition expansion, from
the exact nonnegative polynomial moment at radius ‖z‖. -/
theorem summable_norm_transition_polyValue (E : Environment) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (i : ℕ) (z : ℂ) :
    Summable (fun k : ℕ => ‖(transition E.rates dual t (liveSite E i) (liveSite E k) : ℂ) *
      polyValue E.rates dual k z‖) := by
  apply Summable.of_nonneg_of_le (fun k => norm_nonneg _)
    (f := fun k => transition E.rates dual t (liveSite E i) (liveSite E k) *
      (Q E.rates dual k).eval (-‖z‖))
  · intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (transition_nonneg E dual t ht i k)]
    exact mul_le_mul_of_nonneg_left (PolynomialBounds.norm_polyValue_le E.positive E.halfLine dual k z)
      (transition_nonneg E dual t ht i k)
  · exact (transition_Q_neg_hasSum E dual t ht i (norm_nonneg z)).summable

/-- The source eigenfunction extended by zero to the absorbing cemetery. -/
def qComplex (R : Rates) (dual : Bool) (x : BoundedPaths.State) (z : ℂ) : ℂ :=
  match x with
  | none => 0
  | some n => polyValue R dual n z

private def qPolynomial (R : Rates) (dual : Bool) (x : BoundedPaths.State) : Polynomial ℝ :=
  match x with
  | none => 0
  | some n => Q R dual n

private theorem eval_qPolynomial (R : Rates) (dual : Bool) (x : BoundedPaths.State) (u : ℝ) :
    (qPolynomial R dual x).eval u = q R dual x u := by cases x <;> simp [qPolynomial, q]

private theorem eval₂_qPolynomial (R : Rates) (dual : Bool) (x : BoundedPaths.State) (z : ℂ) :
    (qPolynomial R dual x).eval₂ (algebraMap ℝ ℂ) z = qComplex R dual x z := by
  cases x with
  | none => simp [qPolynomial, qComplex]
  | some n => rfl

private theorem norm_qComplex_le (E : Environment) (dual : Bool) (x : BoundedPaths.State) (z : ℂ) :
    ‖qComplex E.rates dual x z‖ ≤ q E.rates dual x (-‖z‖) := by
  cases x with
  | none => simp [qComplex]
  | some n => exact PolynomialBounds.norm_polyValue_le E.positive E.halfLine dual n z

private theorem holding_polynomial_eigen (E : Environment) (dual : Bool) (n : ℕ) :
    C (birthRate E dual n / E.clock) * qPolynomial E.rates dual (some (n+1)) +
      C (deathRate E dual n / E.clock) * qPolynomial E.rates dual (down n) +
      C (1 - (birthRate E dual n + deathRate E dual n) / E.clock) * qPolynomial E.rates dual (some n) =
      (1 - C E.clock⁻¹ * X) * qPolynomial E.rates dual (some n) := by
  apply Polynomial.funext
  intro u
  simp only [eval_add, eval_mul, eval_C, eval_one, eval_sub, eval_X, eval_qPolynomial]
  have h := holdingAction_q E dual (some n) u
  simp only [holdingAction] at h
  linear_combination h

private theorem holding_qComplex_hasSum (E : Environment) (dual : Bool)
    (x : BoundedPaths.State) (z : ℂ) :
    HasSum (fun y => (holding E dual x y : ℂ) * qComplex E.rates dual y z)
      ((1 - z / (E.clock : ℂ)) * qComplex E.rates dual x z) := by
  cases x with
  | none =>
    have hzero : (fun y => (holding E dual none y : ℂ) * qComplex E.rates dual y z) = 0 := by
      ext y
      by_cases hy : y = none <;> simp [holding, atom, hy, qComplex]
    rw [hzero]
    simp only [qComplex, mul_zero]
    exact hasSum_zero
  | some n =>
    have ha (a : BoundedPaths.State) (m : ℝ) :
        HasSum (fun y => (atom a m y : ℂ) * qComplex E.rates dual y z)
          ((m : ℂ) * qComplex E.rates dual a z) := by
      convert hasSum_ite_eq a ((m : ℂ) * qComplex E.rates dual a z) using 1
      ext y
      by_cases hy : y = a <;> simp [atom, hy]
    have hs := ((ha (some (n+1)) (birthRate E dual n / E.clock)).add
      (ha (down n) (deathRate E dual n / E.clock))).add
      (ha (some n) (1 - (birthRate E dual n + deathRate E dual n) / E.clock))
    have he := congrArg (fun p : Polynomial ℝ => p.eval₂ (algebraMap ℝ ℂ) z)
      (holding_polynomial_eigen E dual n)
    simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_one, eval₂_sub, eval₂_X,
      eval₂_qPolynomial] at he
    change ((birthRate E dual n / E.clock : ℝ) : ℂ) * qComplex E.rates dual (some (n+1)) z +
      ((deathRate E dual n / E.clock : ℝ) : ℂ) * qComplex E.rates dual (down n) z +
      ((1 - (birthRate E dual n + deathRate E dual n) / E.clock : ℝ) : ℂ) *
        qComplex E.rates dual (some n) z = _ at he
    have hv : (1 - (algebraMap ℝ ℂ) E.clock⁻¹ * z) = 1 - z / (E.clock : ℂ) := by
      change 1 - ((E.clock⁻¹ : ℝ) : ℂ) * z = _
      simp only [Complex.ofReal_inv, div_eq_mul_inv]
      ring
    rw [hv] at he
    rw [← he]
    simpa only [holding, Complex.ofReal_add, add_mul] using hs

private theorem holding_power_q_neg_summable (E : Environment) (dual : Bool)
    (n : ℕ) (x : BoundedPaths.State) {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun ab : BoundedPaths.State × BoundedPaths.State => holding E dual x ab.1 *
      DetStructures.matrixPower (holding E dual) n ab.1 ab.2 * q E.rates dual ab.2 (-r)) := by
  apply (summable_prod_of_nonneg (fun ab => mul_nonneg
    (mul_nonneg (holding_nonneg E dual x ab.1)
      ((DetStructures.matrixPower_countingProbability (holding_countingProbability E dual) n ab.1).1 ab.2))
      (q_neg_nonneg E dual ab.2 hr))).2
  constructor
  · intro a
    simpa only [mul_assoc] using (matrixPower_q_neg_hasSum E dual n a hr).summable.mul_left
      (holding E dual x a)
  · simp_rw [mul_assoc, tsum_mul_left, (matrixPower_q_neg_hasSum E dual n _ hr).tsum_eq]
    exact (holdingAction_hasSum E dual x
      (fun a => (1 + r / E.clock)^n * q E.rates dual a (-r))).summable

/-- Complex eigenfunction identity for each actual discrete holding power.
Its double-sum interchange is dominated by the real nonnegative moment. -/
theorem matrixPower_qComplex_hasSum (E : Environment) (dual : Bool) (n : ℕ)
    (x : BoundedPaths.State) (z : ℂ) :
    HasSum (fun y => (DetStructures.matrixPower (holding E dual) n x y : ℂ) *
      qComplex E.rates dual y z)
      ((1 - z / (E.clock : ℂ))^n * qComplex E.rates dual x z) := by
  induction n generalizing x with
  | zero =>
    convert hasSum_ite_eq' x (qComplex E.rates dual x z) using 1
    ext y
    by_cases h : x = y <;> simp [DetStructures.matrixPower, DetStructures.delta, h]
    all_goals simp
  | succ n ih =>
    let a : ℂ := 1 - z / (E.clock : ℂ)
    let F : BoundedPaths.State × BoundedPaths.State → ℂ := fun ab =>
      (holding E dual x ab.1 : ℂ) *
        (DetStructures.matrixPower (holding E dual) n ab.1 ab.2 : ℂ) * qComplex E.rates dual ab.2 z
    have hnorm (ab : BoundedPaths.State × BoundedPaths.State) : ‖F ab‖ ≤ holding E dual x ab.1 *
        DetStructures.matrixPower (holding E dual) n ab.1 ab.2 * q E.rates dual ab.2 (-‖z‖) := by
      dsimp only [F]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (holding_nonneg E dual x ab.1),
        abs_of_nonneg ((DetStructures.matrixPower_countingProbability
          (holding_countingProbability E dual) n ab.1).1 ab.2)]
      exact mul_le_mul_of_nonneg_left (norm_qComplex_le E dual ab.2 z)
        (mul_nonneg (holding_nonneg E dual x ab.1)
          ((DetStructures.matrixPower_countingProbability (holding_countingProbability E dual) n ab.1).1 ab.2))
    have hF : Summable F := (holding_power_q_neg_summable E dual n x (norm_nonneg z)).of_norm_bounded hnorm
    have hsum (b : BoundedPaths.State) :
        (DetStructures.matrixPower (holding E dual) (n+1) x b : ℂ) * qComplex E.rates dual b z =
          ∑' c, F (c,b) := by
      rw [DetStructures.matrixPower]
      dsimp only
      rw [Complex.ofReal_tsum, ← tsum_mul_right]
      apply tsum_congr
      intro c
      simp only [F, Complex.ofReal_mul]
    have hrow (c : BoundedPaths.State) : (∑' b, F (c,b)) =
        (holding E dual x c : ℂ) * (a^n * qComplex E.rates dual c z) := by
      simp only [F, mul_assoc, tsum_mul_left, (ih c).tsum_eq, a]
    have houter : HasSum (fun c => (holding E dual x c : ℂ) *
        (a^n * qComplex E.rates dual c z)) (a^(n+1) * qComplex E.rates dual x z) := by
      convert (holding_qComplex_hasSum E dual x z).mul_left (a^n) using 1
      · ext c; ring
      · dsimp only [a]; rw [pow_succ]; ring
    have hs : Summable (fun b => (DetStructures.matrixPower (holding E dual) (n+1) x b : ℂ) *
        qComplex E.rates dual b z) := hF.prod_symm.prod.congr (fun b => (hsum b).symm)
    apply hs.hasSum_iff.mpr
    calc
      _ = ∑' b, ∑' c, F (c,b) := tsum_congr hsum
      _ = ∑' c, ∑' b, F (c,b) := hF.tsum_comm
      _ = _ := by simp only [hrow]; exact houter.tsum_eq

private theorem poisson_q_neg_joint_summable (E : Environment) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (x : BoundedPaths.State) {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun ny : ℕ × BoundedPaths.State => poissonCoefficient E t ny.1 *
      DetStructures.matrixPower (holding E dual) ny.1 x ny.2 * q E.rates dual ny.2 (-r)) := by
  apply (summable_prod_of_nonneg (fun ny => mul_nonneg
    (mul_nonneg (poissonCoefficient_nonneg E ht ny.1)
      ((DetStructures.matrixPower_countingProbability (holding_countingProbability E dual) ny.1 x).1 ny.2))
      (q_neg_nonneg E dual ny.2 hr))).2
  constructor
  · intro n
    simpa only [mul_assoc] using (matrixPower_q_neg_hasSum E dual n x hr).summable.mul_left
      (poissonCoefficient E t n)
  · simp_rw [mul_assoc, tsum_mul_left, (matrixPower_q_neg_hasSum E dual _ x hr).tsum_eq]
    simpa only [mul_assoc] using (poissonCoefficient_power_hasSum E t r).summable.mul_right
      (q E.rates dual x (-r))

private theorem poissonCoefficient_complex_power_hasSum (E : Environment) (t : ℝ) (z : ℂ) :
    HasSum (fun n => (poissonCoefficient E t n : ℂ) * (1 - z / (E.clock : ℂ))^n)
      (Complex.exp (-(t : ℂ) * z)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp
    (((E.clock * t : ℝ) : ℂ) * (1 - z / (E.clock : ℂ)))).mul_left
      (Complex.exp (-((E.clock * t : ℝ) : ℂ)))
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add] at h
  convert h using 1
  · ext n
    simp only [poissonCoefficient, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_natCast, mul_pow]
    ring
  · congr 1
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr E.clock_pos.ne']
    ring

/-- Exact complex polynomial moment of the actual bounded-chain evolution.
The Poisson/state interchange is absolutely convergent by the nonnegative
moment with radius ‖z‖. -/
theorem kernel_qComplex_hasSum (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (x : BoundedPaths.State) (z : ℂ) :
    HasSum (fun y => (BoundedPaths.kernel E dual t x y : ℂ) * qComplex E.rates dual y z)
      (Complex.exp (-(t : ℂ) * z) * qComplex E.rates dual x z) := by
  let F : ℕ × BoundedPaths.State → ℂ := fun ny => (poissonCoefficient E t ny.1 : ℂ) *
    (DetStructures.matrixPower (holding E dual) ny.1 x ny.2 : ℂ) * qComplex E.rates dual ny.2 z
  have hnorm (ny : ℕ × BoundedPaths.State) : ‖F ny‖ ≤ poissonCoefficient E t ny.1 *
      DetStructures.matrixPower (holding E dual) ny.1 x ny.2 * q E.rates dual ny.2 (-‖z‖) := by
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (poissonCoefficient_nonneg E ht ny.1),
      abs_of_nonneg ((DetStructures.matrixPower_countingProbability
        (holding_countingProbability E dual) ny.1 x).1 ny.2)]
    exact mul_le_mul_of_nonneg_left (norm_qComplex_le E dual ny.2 z)
      (mul_nonneg (poissonCoefficient_nonneg E ht ny.1)
        ((DetStructures.matrixPower_countingProbability (holding_countingProbability E dual) ny.1 x).1 ny.2))
  have hF : Summable F := (poisson_q_neg_joint_summable E dual t ht x (norm_nonneg z)).of_norm_bounded hnorm
  have hterm (y : BoundedPaths.State) : (BoundedPaths.kernel E dual t x y : ℂ) *
      qComplex E.rates dual y z = ∑' n, F (n,y) := by
    rw [kernel_eq_tsum_poissonCoefficient, Complex.ofReal_tsum, ← tsum_mul_right]
    apply tsum_congr
    intro n
    simp only [F, Complex.ofReal_mul]
  have hrow (n : ℕ) : (∑' y, F (n,y)) = (poissonCoefficient E t n : ℂ) *
      ((1 - z / (E.clock : ℂ))^n * qComplex E.rates dual x z) := by
    simp only [F, mul_assoc, tsum_mul_left, (matrixPower_qComplex_hasSum E dual n x z).tsum_eq]
  have houter : HasSum (fun n => (poissonCoefficient E t n : ℂ) *
      ((1 - z / (E.clock : ℂ))^n * qComplex E.rates dual x z))
      (Complex.exp (-(t : ℂ) * z) * qComplex E.rates dual x z) := by
    simpa only [mul_assoc] using (poissonCoefficient_complex_power_hasSum E t z).mul_right
      (qComplex E.rates dual x z)
  have hs : Summable (fun y => (BoundedPaths.kernel E dual t x y : ℂ) * qComplex E.rates dual y z) :=
    hF.prod_symm.prod.congr (fun y => (hterm y).symm)
  apply hs.hasSum_iff.mpr
  calc
    _ = ∑' y, ∑' n, F (n,y) := tsum_congr hterm
    _ = ∑' n, ∑' y, F (n,y) := hF.tsum_comm
    _ = _ := by simp only [hrow]; exact houter.tsum_eq

/-- Literal source (64), as a genuine absolutely summable complex series of
actual live-site transition coefficients. Both original and killed-dual
parities are included; the cemetery term is zero. -/
theorem transition_polyValue_hasSum (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (i : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ => (transition E.rates dual t (liveSite E i) (liveSite E k) : ℂ) *
      polyValue E.rates dual k z) (Complex.exp (-(t : ℂ) * z) * polyValue E.rates dual i z) := by
  have h := kernel_qComplex_hasSum E dual t ht (some i) z
  have hn (x : BoundedPaths.State) (hx : x ∉ Set.range (some : ℕ → BoundedPaths.State)) :
      (BoundedPaths.kernel E dual t (some i) x : ℂ) * qComplex E.rates dual x z = 0 := by
    cases x with
    | none => simp [qComplex]
    | some n => exact False.elim (hx ⟨n,rfl⟩)
  have hlive := ((Option.some_injective ℕ).hasSum_iff hn).2 h
  simpa only [Function.comp_def, qComplex, transition_eq_kernel E dual t ht] using hlive

/-- The same actual series with its coefficients identified as the spectral
integrals against the constructed active measure. This supplies source (64)
without an external spectral-existence premise. -/
theorem spectral_polyValue_hasSum (E : Environment) (dual : Bool) (t : ℝ) (ht : 0 ≤ t)
    (i : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ =>
      ((weight (activeRates E.rates dual) k *
        ∫ u, Real.exp (-t * u) * (Q E.rates dual i).eval u * (Q E.rates dual k).eval u
          ∂BoundedSpectralMeasure.activeMeasure E dual : ℝ) : ℂ) * polyValue E.rates dual k z)
      (Complex.exp (-(t : ℂ) * z) * polyValue E.rates dual i z) := by
  simpa only [BoundedSpectralMeasure.transition_eq_integral E dual t ht] using
    transition_polyValue_hasSum E dual t ht i z

private theorem norm_transition_polyValue_le (E : Environment) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (i k : ℕ) (z : ℂ) :
    ‖(transition E.rates dual t (liveSite E i) (liveSite E k) : ℂ) * polyValue E.rates dual k z‖ ≤
      transition E.rates dual t (liveSite E i) (liveSite E k) * (Q E.rates dual k).eval (-‖z‖) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (transition_nonneg E dual t ht i k)]
  exact mul_le_mul_of_nonneg_left (PolynomialBounds.norm_polyValue_le E.positive E.halfLine dual k z)
    (transition_nonneg E dual t ht i k)

/-- The literal absolute-series bound in source (64), for both parities. -/
theorem tsum_norm_transition_polyValue_le (E : Environment) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (i : ℕ) (z : ℂ) :
    (∑' k : ℕ, ‖(transition E.rates dual t (liveSite E i) (liveSite E k) : ℂ) *
      polyValue E.rates dual k z‖) ≤ Real.exp (t * ‖z‖) * (Q E.rates dual i).eval (-‖z‖) := by
  have hm := transition_Q_neg_hasSum E dual t ht i (norm_nonneg z)
  calc
    _ ≤ ∑' k : ℕ, transition E.rates dual t (liveSite E i) (liveSite E k) *
        (Q E.rates dual k).eval (-‖z‖) :=
      (summable_norm_transition_polyValue E dual t ht i z).tsum_le_tsum
        (fun k => norm_transition_polyValue_le E dual t ht i k z) hm.summable
    _ = _ := hm.tsum_eq

private theorem poissonCoefficient_le_time_majorant (E : Environment) {t T : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) (n : ℕ) :
    poissonCoefficient E t n ≤ Real.exp (E.clock * T) * poissonCoefficient E T n := by
  have hT : 0 ≤ T := ht.trans htT
  have hexp : Real.exp (-(E.clock * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg E.clock_pos.le ht))
  have hp : (E.clock * t)^n ≤ (E.clock * T)^n :=
    pow_le_pow_left₀ (mul_nonneg E.clock_pos.le ht)
      (mul_le_mul_of_nonneg_left htT E.clock_pos.le) n
  have hnum : Real.exp (-(E.clock * t)) * (E.clock * t)^n ≤ (E.clock * T)^n := by
    simpa only [one_mul] using mul_le_mul hexp hp
      (pow_nonneg (mul_nonneg E.clock_pos.le ht) n) (show (0 : ℝ) ≤ 1 by norm_num)
  have hcancel : Real.exp (E.clock * T) * Real.exp (-(E.clock * T)) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    poissonCoefficient E t n ≤ (E.clock * T)^n / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
    _ = Real.exp (E.clock * T) * poissonCoefficient E T n := by
      unfold poissonCoefficient
      rw [mul_div_assoc, ← mul_assoc, hcancel, one_mul]

private theorem summable_poisson_matrixPower (E : Environment) (dual : Bool) (t : ℝ)
    (ht : 0 ≤ t) (x y : BoundedPaths.State) :
    Summable (fun n => poissonCoefficient E t n * DetStructures.matrixPower (holding E dual) n x y) := by
  have hc : Summable (poissonCoefficient E t) := by
    simpa only [zero_div, add_zero, one_pow, mul_one] using (poissonCoefficient_power_hasSum E t 0).summable
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (poissonCoefficient_nonneg E ht n)
      ((DetStructures.matrixPower_countingProbability (holding_countingProbability E dual) n x).1 y)) _ hc
  intro n
  exact mul_le_of_le_one_right (poissonCoefficient_nonneg E ht n)
    (DetStructures.countingProbability_le_one
      (DetStructures.matrixPower_countingProbability (holding_countingProbability E dual) n x) y)

/-- A single later-time kernel supplies a uniform summable majorant for all
earlier times in a bounded interval. -/
theorem transition_le_time_majorant (E : Environment) (dual : Bool) {t T : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) (i k : ℕ) :
    transition E.rates dual t (liveSite E i) (liveSite E k) ≤
      Real.exp (E.clock * T) * transition E.rates dual T (liveSite E i) (liveSite E k) := by
  have hT := ht.trans htT
  rw [transition_eq_kernel E dual t ht, transition_eq_kernel E dual T hT,
    kernel_eq_tsum_poissonCoefficient, kernel_eq_tsum_poissonCoefficient, ← tsum_mul_left]
  apply (summable_poisson_matrixPower E dual t ht (some i) (some k)).tsum_le_tsum _
    ((summable_poisson_matrixPower E dual T hT (some i) (some k)).mul_left (Real.exp (E.clock * T)))
  intro n
  have h := mul_le_mul_of_nonneg_right (poissonCoefficient_le_time_majorant E ht htT n)
    ((DetStructures.matrixPower_countingProbability (holding_countingProbability E dual) n (some i)).1 (some k))
  simpa only [mul_assoc] using h

/-- Uniform convergence in both time and complex argument on every source
rectangle 0≤t≤T, |z|≤R. The majorant is an actual later-time polynomial
moment, so this does not rely on a formal power-series exchange. -/
theorem tendstoUniformlyOn_transition_polyValue (E : Environment) (dual : Bool)
    (i : ℕ) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun N : ℕ => fun tz : ℝ × ℂ => ∑ k ∈ Finset.range N,
      (transition E.rates dual tz.1 (liveSite E i) (liveSite E k) : ℂ) * polyValue E.rates dual k tz.2)
      (fun tz => Complex.exp (-(tz.1 : ℂ) * tz.2) * polyValue E.rates dual i tz.2) atTop
      {tz : ℝ × ℂ | 0 ≤ tz.1 ∧ tz.1 ≤ T ∧ ‖tz.2‖ ≤ R} := by
  let u : ℕ → ℝ := fun k => Real.exp (E.clock * T) *
    (transition E.rates dual T (liveSite E i) (liveSite E k) * (Q E.rates dual k).eval (-R))
  have hu : Summable u :=
    (transition_Q_neg_hasSum E dual T hT i hR).summable.mul_left (Real.exp (E.clock * T))
  have hbound (k : ℕ) (tz : ℝ × ℂ)
      (htz : tz ∈ {tz : ℝ × ℂ | 0 ≤ tz.1 ∧ tz.1 ≤ T ∧ ‖tz.2‖ ≤ R}) :
      ‖(transition E.rates dual tz.1 (liveSite E i) (liveSite E k) : ℂ) *
        polyValue E.rates dual k tz.2‖ ≤ u k := by
    calc
      _ ≤ transition E.rates dual tz.1 (liveSite E i) (liveSite E k) *
          (Q E.rates dual k).eval (-‖tz.2‖) := norm_transition_polyValue_le E dual tz.1 htz.1 i k tz.2
      _ ≤ transition E.rates dual tz.1 (liveSite E i) (liveSite E k) *
          (Q E.rates dual k).eval (-R) :=
        mul_le_mul_of_nonneg_left (PolynomialBounds.Q_neg_eval_mono E.positive E.halfLine dual k
          (norm_nonneg tz.2) htz.2.2) (transition_nonneg E dual tz.1 htz.1 i k)
      _ ≤ (Real.exp (E.clock * T) * transition E.rates dual T (liveSite E i) (liveSite E k)) *
          (Q E.rates dual k).eval (-R) :=
        mul_le_mul_of_nonneg_right (transition_le_time_majorant E dual htz.1 htz.2.1 i k)
          (PolynomialBounds.Q_neg_eval_pos E.positive E.halfLine dual k hR).le
      _ = u k := by dsimp only [u]; ring
  have huni := tendstoUniformlyOn_tsum_nat hu hbound
  apply huni.congr_right
  intro tz htz
  exact (transition_polyValue_hasSum E dual tz.1 htz.1 i tz.2).tsum_eq

/-- The source absolute-series bound with the actual spectral integral
coefficients displayed explicitly. -/
theorem tsum_norm_spectral_polyValue_le (E : Environment) (dual : Bool)
    (t : ℝ) (ht : 0 ≤ t) (i : ℕ) (z : ℂ) :
    (∑' k : ℕ, ‖((weight (activeRates E.rates dual) k *
      ∫ u, Real.exp (-t * u) * (Q E.rates dual i).eval u * (Q E.rates dual k).eval u
        ∂BoundedSpectralMeasure.activeMeasure E dual : ℝ) : ℂ) * polyValue E.rates dual k z‖) ≤
      Real.exp (t * ‖z‖) * (Q E.rates dual i).eval (-‖z‖) := by
  simpa only [BoundedSpectralMeasure.transition_eq_integral E dual t ht] using
    tsum_norm_transition_polyValue_le E dual t ht i z

/-- Literal source (64) uniform convergence with actual constructed spectral
coefficients, on every rectangle 0≤t≤T and |z|≤R. -/
theorem tendstoUniformlyOn_spectral_polyValue (E : Environment) (dual : Bool)
    (i : ℕ) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun N : ℕ => fun tz : ℝ × ℂ => ∑ k ∈ Finset.range N,
      ((weight (activeRates E.rates dual) k *
        ∫ u, Real.exp (-tz.1 * u) * (Q E.rates dual i).eval u * (Q E.rates dual k).eval u
          ∂BoundedSpectralMeasure.activeMeasure E dual : ℝ) : ℂ) * polyValue E.rates dual k tz.2)
      (fun tz => Complex.exp (-(tz.1 : ℂ) * tz.2) * polyValue E.rates dual i tz.2) atTop
      {tz : ℝ × ℂ | 0 ≤ tz.1 ∧ tz.1 ≤ T ∧ ‖tz.2‖ ≤ R} := by
  apply (tendstoUniformlyOn_transition_polyValue E dual i hT hR).congr
  filter_upwards with N tz htz
  apply Finset.sum_congr rfl
  intro k hk
  rw [BoundedSpectralMeasure.transition_eq_integral E dual tz.1 htz.1]

end KM.UniformSpectralExpansion
