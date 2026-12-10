module

public import KM.FiniteBoxComparison
public import KM.SpectralBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Conditional spectral representation for the actual uniformized half-line
birth--death chain. The orthogonality measure remains an explicit input. -/
@[expose] public section
noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators
namespace KM.SpectralTransition
open BoundedPaths

/-- The eigenfunction vanishes at the absorbing cemetery. -/
def q (R : Rates) (dual : Bool) (x : BoundedPaths.State) (u : ℝ) : ℝ :=
  match x with
  | none => 0
  | some n => (Q R dual n).eval u

@[simp] theorem q_none (R : Rates) (dual : Bool) (u : ℝ) : q R dual none u = 0 := rfl
@[simp] theorem q_some (R : Rates) (dual : Bool) (n : ℕ) (u : ℝ) :
    q R dual (some n) u = (Q R dual n).eval u := rfl

/-- Pointwise eigenrelation, including the killed dual's edge at zero. -/
theorem holdingAction_q (E : Environment) (dual : Bool) (x : BoundedPaths.State) (u : ℝ) :
    holdingAction E dual x (fun z => q E.rates dual z u) =
      (1 - u / E.clock) * q E.rates dual x u := by
  cases x with
  | none => simp [holdingAction]
  | some n =>
    cases n with
    | zero =>
      cases dual with
      | false =>
        have h := congrArg (fun p : Polynomial ℝ => p.eval u)
          (Q_false_initial E.positive E.halfLine)
        simp only [eval_mul, eval_C, eval_sub, eval_X] at h
        simp only [holdingAction, q, Q_zero, eval_one, birthRate, deathRate,
          Bool.false_eq_true, ite_false, down, Nat.cast_zero, original_death_zero E, Nat.zero_add]
        field_simp [E.clock_pos.ne']
        nlinarith [h]
      | true =>
        have h := congrArg (fun p : Polynomial ℝ => p.eval u)
          (Q_true_initial E.positive)
        simp only [eval_mul, eval_C, eval_sub, eval_X] at h
        simp only [holdingAction, q, Q_zero, eval_one, birthRate, deathRate,
          ite_true, down, Int.natCast_zero, zero_add]
        field_simp [E.clock_pos.ne']
        nlinarith [h]
    | succ n =>
      cases dual with
      | false =>
        have h := congrArg (fun p : Polynomial ℝ => p.eval u)
          (Q_false_recurrence E.positive n)
        simp only [eval_mul, eval_C, eval_sub, eval_X] at h
        simp only [holdingAction, q, birthRate, deathRate, Bool.false_eq_true,
          ite_false, down, Nat.cast_add, Nat.cast_one]
        have hn : n + 1 + 1 = n + 2 := by omega
        rw [hn]
        field_simp [E.clock_pos.ne']
        nlinarith [h]
      | true =>
        have h := congrArg (fun p : Polynomial ℝ => p.eval u)
          (Q_true_recurrence E.positive n)
        simp only [eval_mul, eval_C, eval_sub, eval_X] at h
        simp only [holdingAction, q, birthRate, deathRate, ite_true, down,
          Nat.cast_add, Nat.cast_one]
        have hn : n + 1 + 1 = n + 2 := by omega
        rw [hn]
        have hz : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
        rw [hz]
        field_simp [E.clock_pos.ne']
        nlinarith [h]

/-- Finite support permits integrating the holding action without a countable
interchange theorem or a boundedness assumption on the test function. -/
theorem integral_holdingAction (E : Environment) (dual : Bool)
    {w : Measure ℝ} (f : BoundedPaths.State → ℝ → ℝ)
    (hf : ∀ z, Integrable (f z) w) (x : BoundedPaths.State) :
    (∫ u, holdingAction E dual x (fun z => f z u) ∂w) =
      holdingAction E dual x (fun z => ∫ u, f z u ∂w) := by
  cases x with
  | none => rfl
  | some n =>
    simp only [holdingAction]
    have h1 : Integrable (fun u => birthRate E dual n *
        (f (some (n + 1)) u - f (some n) u)) w :=
      ((hf _).sub (hf _)).const_mul _
    have h2 : Integrable (fun u => deathRate E dual n *
        (f (down n) u - f (some n) u)) w :=
      ((hf _).sub (hf _)).const_mul _
    calc
      _ = (∫ u, f (some n) u ∂w) +
          ∫ u, (birthRate E dual n * (f (some (n + 1)) u - f (some n) u) +
            deathRate E dual n * (f (down n) u - f (some n) u)) / E.clock ∂w :=
        integral_add (hf _) ((h1.add h2).div_const E.clock)
      _ = _ := by
        rw [integral_div, integral_add h1 h2, integral_const_mul, integral_const_mul,
          integral_sub (hf _) (hf _), integral_sub (hf _) (hf _)]


/-- Reinterpreting the chosen recurrence as the original recurrence of its
active rate array does not alter its polynomials. -/
@[simp] theorem Q_active_false (R : Rates) (dual : Bool) (n : ℕ) :
    Q (activeRates R dual) false n = Q R dual n := by
  simp only [Q, activeRates, Bool.false_eq_true, ite_false]

theorem active_weight_pos (E : Environment) (dual : Bool) (n : ℕ) :
    0 < weight (activeRates E.rates dual) n := by
  cases dual
  · exact E.positive.weight_nat_pos n
  · exact E.positive.dualWeight_nat_pos n

/-- Compactness bounds the uniformization multiplier, without requiring any
relation between the clock chosen from rate bounds and the support radius. -/
theorem exists_multiplier_bound (E : Environment) {w : Measure ℝ}
    (hc : IsCompact w.support) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ u ∂w, ‖1 - u / E.clock‖ ≤ C := by
  obtain ⟨C, hC⟩ := hc.bddAbove_image
    (show ContinuousOn (fun u : ℝ => ‖1 - u / E.clock‖) w.support by fun_prop)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [w.support_mem_ae] with u hu
  exact (hC (Set.mem_image_of_mem _ hu)).trans (le_max_left _ _)

theorem integrable_power_q_mul (E : Environment) (dual : Bool) {w : Measure ℝ}
    (hw : SpectralMeasureSpec (activeRates E.rates dual) w)
    {C : ℝ} (_hC : 0 ≤ C) (hb : ∀ᵐ u ∂w, ‖1 - u / E.clock‖ ≤ C)
    (k : ℕ) (x : BoundedPaths.State) (m : ℕ) :
    Integrable (fun u => (1 - u / E.clock) ^ k *
      q E.rates dual x u * (Q E.rates dual m).eval u) w := by
  cases x with
  | none => simp
  | some n =>
    have hp : Integrable (fun u => (Q E.rates dual n).eval u *
        (Q E.rates dual m).eval u) w := by
      simpa only [Q_active_false] using (hw.2.2 n m).1
    have h := hp.bdd_mul
      (show AEStronglyMeasurable (fun u : ℝ => (1 - u / E.clock)^k) w by
        exact Continuous.aestronglyMeasurable (by fun_prop))
      (show ∀ᵐ u ∂w, ‖(1 - u / E.clock)^k‖ ≤ C^k by
        filter_upwards [hb] with u hu
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hu k)
    simpa only [q_some, mul_assoc] using h

/-- Every actual holding-matrix power is the orthogonality integral. -/
theorem matrixPower_eq_integral (E : Environment) (dual : Bool) {w : Measure ℝ}
    (hw : SpectralMeasureSpec (activeRates E.rates dual) w)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ u ∂w, ‖1 - u / E.clock‖ ≤ C)
    (k : ℕ) (x : BoundedPaths.State) (m : ℕ) :
    DetStructures.matrixPower (holding E dual) k x (some m) =
      weight (activeRates E.rates dual) m *
        ∫ u, (1 - u / E.clock) ^ k * q E.rates dual x u *
          (Q E.rates dual m).eval u ∂w := by
  induction k generalizing x with
  | zero =>
    cases x with
    | none => simp [DetStructures.matrixPower, DetStructures.delta]
    | some n =>
      simp only [DetStructures.matrixPower, pow_zero, one_mul, q_some]
      have hi := (hw.2.2 n m).2
      simp only [Q_active_false] at hi
      rw [hi]
      by_cases hn : n = m
      · subst n
        simp [DetStructures.delta, ne_of_gt (active_weight_pos E dual m)]
      · simp [DetStructures.delta, hn]
  | succ k ih =>
    simp only [DetStructures.matrixPower]
    rw [holdingAction_eq_tsum]
    simp_rw [ih]
    let f : BoundedPaths.State → ℝ → ℝ := fun z u =>
      (1 - u / E.clock)^k * q E.rates dual z u * (Q E.rates dual m).eval u
    have hfi : ∀ z, Integrable (f z) w :=
      fun z => integrable_power_q_mul E dual hw hC hb k z m
    have hlin (u : ℝ) : holdingAction E dual x (fun z => f z u) =
        (1 - u / E.clock)^(k+1) * q E.rates dual x u *
          (Q E.rates dual m).eval u := by
      have he := holdingAction_q E dual x u
      cases x with
      | none => simp [holdingAction, f]
      | some n =>
        dsimp only [holdingAction, f] at he ⊢
        rw [pow_succ]
        linear_combination (1 - u / E.clock)^k * (Q E.rates dual m).eval u * he
    have hscale (a : ℝ) (g : BoundedPaths.State → ℝ) :
        holdingAction E dual x (fun z => a * g z) = a * holdingAction E dual x g := by
      cases x with
      | none => rfl
      | some n => simp only [holdingAction]; ring
    rw [hscale, ← integral_holdingAction E dual f hfi x]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall hlin)

                                                                         
                                                                            
                                                                               
                                                                            
                                           
theorem poisson_power_hasSum (a z : ℝ) :
    HasSum (fun k : ℕ => (Real.exp (-a) * a^k / (k.factorial : ℝ)) * z^k)
      (Real.exp (a * (z - 1))) := by
  convert (NormedSpace.expSeries_div_hasSum_exp (a * z)).mul_left
    (Real.exp (-a)) using 1
  · ext k
    simp only [mul_pow]
    ring
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    congr 1
    ring

/-- Absolute-integral control for the Poisson spectral series. -/
theorem summable_integral_norm_poisson (E : Environment) (dual : Bool)
    {w : Measure ℝ} (hw : SpectralMeasureSpec (activeRates E.rates dual) w)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ u ∂w, ‖1 - u / E.clock‖ ≤ C)
    (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    Summable (fun k : ℕ => ∫ u,
      ‖(Real.exp (-(E.clock*t)) * (E.clock*t)^k / (k.factorial : ℝ)) *
        ((1-u/E.clock)^k * (Q E.rates dual n).eval u *
          (Q E.rates dual m).eval u)‖ ∂w) := by
  let a := E.clock * t
  let g := fun u => (Q E.rates dual n).eval u * (Q E.rates dual m).eval u
  have ha : 0 ≤ a := mul_nonneg E.clock_pos.le ht
  have hg : Integrable g w := by
    simpa only [Q_active_false] using (hw.2.2 n m).1
  have hc (k : ℕ) : 0 ≤ Real.exp (-a) * a^k / (k.factorial : ℝ) := by positivity
  have hmajor := ((poisson_power_hasSum a C).summable.mul_right (∫ u, ‖g u‖ ∂w))
  apply Summable.of_nonneg_of_le (fun k => integral_nonneg (fun u => norm_nonneg _))
    (fun k => ?_) hmajor
  have hi := (integrable_power_q_mul E dual hw hC hb k (some n) m).const_mul
    (Real.exp (-a) * a^k / (k.factorial : ℝ))
  have hb' : ∀ᵐ u ∂w,
      ‖(Real.exp (-a) * a^k / (k.factorial : ℝ)) *
        ((1-u/E.clock)^k * (Q E.rates dual n).eval u *
          (Q E.rates dual m).eval u)‖ ≤
      ((Real.exp (-a) * a^k / (k.factorial : ℝ)) * C^k) * ‖g u‖ := by
    filter_upwards [hb] with u hu
    simp only [g, mul_assoc, norm_mul, norm_pow, Real.norm_of_nonneg (hc k)]
    gcongr
  have hh := integral_mono_ae hi.norm (hg.norm.const_mul
    ((Real.exp (-a) * a^k / (k.factorial : ℝ)) * C^k)) hb'
  simpa only [integral_const_mul, q_some, a] using hh

/-- Interchange is justified by the explicit summable absolute-integral bound. -/
theorem poisson_integral (E : Environment) (dual : Bool) {w : Measure ℝ}
    (hw : SpectralMeasureSpec (activeRates E.rates dual) w)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ u ∂w, ‖1 - u / E.clock‖ ≤ C)
    (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    (∑' k : ℕ, (Real.exp (-(E.clock*t)) * (E.clock*t)^k / (k.factorial : ℝ)) *
      ∫ u, (1-u/E.clock)^k * (Q E.rates dual n).eval u *
        (Q E.rates dual m).eval u ∂w) =
    ∫ u, Real.exp (-t*u) * (Q E.rates dual n).eval u *
      (Q E.rates dual m).eval u ∂w := by
  have hi (k : ℕ) := (integrable_power_q_mul E dual hw hC hb k (some n) m).const_mul
    (Real.exp (-(E.clock*t)) * (E.clock*t)^k / (k.factorial : ℝ))
  have he := integral_tsum_of_summable_integral_norm hi
    (summable_integral_norm_poisson E dual hw hC hb t ht n m)
  simp only [integral_const_mul, q_some] at he
  rw [he]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro u
  have hh := (poisson_power_hasSum (E.clock*t) (1-u/E.clock)).mul_right
    ((Q E.rates dual n).eval u * (Q E.rates dual m).eval u)
  have hex : E.clock*t*((1-u/E.clock)-1) = -t*u := by
    field_simp [E.clock_pos.ne']
    ring
  rw [hex] at hh
  simpa only [mul_assoc] using hh.tsum_eq

/-- Compact support makes every continuous multiplier of an orthogonality
product integrable. This records the analytic well-posedness separately. -/
theorem integrable_continuous_mul (E : Environment) (dual : Bool)
    {w : Measure ℝ} (hw : SpectralMeasureSpec (activeRates E.rates dual) w)
    (hc : IsCompact w.support) {f : ℝ → ℝ} (hf : Continuous f) (n m : ℕ) :
    Integrable (fun u => f u * (Q E.rates dual n).eval u *
      (Q E.rates dual m).eval u) w := by
  obtain ⟨B, hB⟩ := hc.bddAbove_image hf.norm.continuousOn
  have hp : Integrable (fun u => (Q E.rates dual n).eval u *
      (Q E.rates dual m).eval u) w := by
    simpa only [Q_active_false] using (hw.2.2 n m).1
  have hb : ∀ᵐ u ∂w, ‖f u‖ ≤ B := by
    filter_upwards [w.support_mem_ae] with u hu
    exact hB (Set.mem_image_of_mem _ hu)
  simpa only [mul_assoc] using hp.bdd_mul hf.aestronglyMeasurable hb

/-- The spectral transition integral has an integrable exponential integrand
for every real time; the transition identity below uses nonnegative time. -/
theorem integrable_exp_q_mul (E : Environment) (dual : Bool) {w : Measure ℝ}
    (hw : SpectralMeasureSpec (activeRates E.rates dual) w)
    (hc : IsCompact w.support) (t : ℝ) (n m : ℕ) :
    Integrable (fun u => Real.exp (-t*u) * (Q E.rates dual n).eval u *
      (Q E.rates dual m).eval u) w :=
  integrable_continuous_mul E dual hw hc (by fun_prop) n m

/-- Actual bounded-chain spectral representation, conditional only on the
specified orthogonality measure and compact support. -/
theorem kernel_eq_integral (E : Environment) (dual : Bool) {w : Measure ℝ}
    (hw : SpectralMeasureSpec (activeRates E.rates dual) w)
    (hc : IsCompact w.support) (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    BoundedPaths.kernel E dual t (some n) (some m) =
      weight (activeRates E.rates dual) m *
        ∫ u, Real.exp (-t*u) * (Q E.rates dual n).eval u *
          (Q E.rates dual m).eval u ∂w := by
  obtain ⟨C, hC, hb⟩ := exists_multiplier_bound E hc
  simp only [BoundedPaths.kernel, DetStructures.poissonEvolution,
    matrixPower_eq_integral E dual hw hC hb, q_some]
  rw [← tsum_mul_left]
  have he : (∑' k : ℕ, Real.exp (-E.clock*t) *
      ((E.clock*t)^k / (k.factorial : ℝ) *
        (weight (activeRates E.rates dual) m *
          ∫ u, (1-u/E.clock)^k * (Q E.rates dual n).eval u *
            (Q E.rates dual m).eval u ∂w))) =
      weight (activeRates E.rates dual) m *
        ∑' k : ℕ, (Real.exp (-(E.clock*t)) * (E.clock*t)^k / (k.factorial : ℝ)) *
          ∫ u, (1-u/E.clock)^k * (Q E.rates dual n).eval u *
            (Q E.rates dual m).eval u ∂w := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [show -E.clock*t = -(E.clock*t) by ring]
    simp only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  rw [he, poisson_integral E dual hw hC hb t ht n m]

                                                               
theorem transition_eq_integral (E : Environment) (dual : Bool) {w : Measure ℝ}
    (hw : SpectralMeasureSpec (activeRates E.rates dual) w)
    (hc : IsCompact w.support) (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    transition E.rates dual t (liveSite E n) (liveSite E m) =
      weight (activeRates E.rates dual) m *
        ∫ u, Real.exp (-t*u) * (Q E.rates dual n).eval u *
          (Q E.rates dual m).eval u ∂w := by
  rw [FiniteBoxComparison.transition_eq_kernel E dual t ht]
  exact kernel_eq_integral E dual hw hc t ht n m

/-- The reflecting original chain's source spectral transition formula. -/
theorem original_transition_eq_integral (E : Environment) {w : Measure ℝ}
    (hw : SpectralMeasureSpec E.rates w) (hc : IsCompact w.support)
    (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) :
    transition E.rates false t (liveSite E n) (liveSite E m) =
      weight E.rates m * ∫ u, Real.exp (-t*u) * (Q E.rates false n).eval u *
        (Q E.rates false m).eval u ∂w :=
  transition_eq_integral E false hw hc t ht n m

end KM.SpectralTransition
