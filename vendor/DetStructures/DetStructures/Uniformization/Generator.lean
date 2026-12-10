module

public import DetStructures.Uniformization.Semigroup
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! Differentiating the actual Poisson series at time zero. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures

theorem factorial_deriv_summable : Summable (fun n : ℕ => (n : ℝ) / (n.factorial : ℝ)) := by
  apply (summable_nat_add_iff 1).1
  convert NormedSpace.expSeries_div_summable (1 : ℝ) using 1
  ext n
  simp only [one_pow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- A bounded coefficient exponential series has the expected first derivative. -/
theorem bounded_expSeries_hasDerivAt_zero (q : ℕ → ℝ) (hq : ∀ n, ‖q n‖ ≤ 1) :
    HasDerivAt (fun v : ℝ => ∑' n : ℕ, v ^ n / (n.factorial : ℝ) * q n) (q 1) 0 := by
  let g (n : ℕ) (v : ℝ) := v ^ n / (n.factorial : ℝ) * q n
  let g' (n : ℕ) (v : ℝ) := (n : ℝ) * v ^ (n - 1) / (n.factorial : ℝ) * q n
  have hg (n : ℕ) (v : ℝ) : HasDerivAt (g n) (g' n v) v := by
    simpa only [g, g', mul_one, id_eq, Pi.pow_apply] using
      (((hasDerivAt_id v).pow n).div_const (n.factorial : ℝ)).mul_const (q n)
  have hbound (n : ℕ) (v : ℝ) (hv : v ∈ Set.Ioo (-1 : ℝ) 1) :
      ‖g' n v‖ ≤ (n : ℝ) / (n.factorial : ℝ) := by
    have hv' : ‖v‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hv.1.le, hv.2.le⟩
    have hpow : ‖v‖ ^ (n - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hv'
    dsimp only [g']
    rw [norm_mul, norm_div, norm_mul, norm_natCast, norm_pow, norm_natCast]
    calc
      _ ≤ (n : ℝ) * 1 / (n.factorial : ℝ) * 1 := by gcongr; exact hq n
      _ = _ := by ring
  have hzero : Summable (fun n => g n 0) := by
    apply (hasSum_single 0 (fun n hn => ?_)).summable
    simp [g, zero_pow hn]
  have h := hasDerivAt_tsum_of_isPreconnected factorial_deriv_summable
    isOpen_Ioo (convex_Ioo (-1 : ℝ) 1).isPreconnected
    (fun n v _ => hg n v) hbound
    (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num) hzero
    (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num)
  have hsum : (∑' n : ℕ, g' n 0) = q 1 := by
    rw [tsum_eq_single 1]
    · norm_num [g']
    · intro n hn
      cases n with
      | zero => simp [g']
      | succ n =>
        have hn' : n ≠ 0 := by omega
        simp [g', zero_pow hn']
  rw [hsum] at h
  exact h

theorem matrixPower_one {α : Type*} (p : α → α → ℝ) (a b : α) :
    matrixPower p 1 a b = p a b := by
  simp only [matrixPower, delta]
  simp

/-- The derivative at zero is the generator associated with the embedded step. -/
theorem poissonEvolution_hasDerivAt_zero {α : Type*} {p : α → α → ℝ}
    (hp : ∀ a, CountingProbability (p a)) (c : ℝ) (a b : α) :
    HasDerivAt (fun t => poissonEvolution c p t a b) (c * (p a b - delta a b)) 0 := by
  have hq (n : ℕ) : ‖matrixPower p n a b‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg ((matrixPower_countingProbability hp n a).1 b)]
    exact countingProbability_le_one (matrixPower_countingProbability hp n a) b
  have hout : HasDerivAt (fun v : ℝ =>
      ∑' n : ℕ, v ^ n / (n.factorial : ℝ) * matrixPower p n a b)
      (matrixPower p 1 a b) (c * 0) := by
    simpa only [mul_zero] using
      bounded_expSeries_hasDerivAt_zero (fun n => matrixPower p n a b) hq
  have h := hout.comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul c)
  have he := ((hasDerivAt_id (0 : ℝ)).const_mul (-c)).exp
  have hprod := he.mul h
  have hsum : (∑' n : ℕ, (0 : ℝ) ^ n / (n.factorial : ℝ) * matrixPower p n a b) =
      delta a b := by
    simpa only [poissonEvolution, mul_zero, Real.exp_zero, one_mul] using
      poissonEvolution_zero 0 p a b
  convert hprod using 1
  · ext t
    simp only [poissonEvolution, neg_mul, Pi.mul_apply, Function.comp_apply, id_eq]
  · simp only [Function.comp_apply, id_eq, mul_zero, Real.exp_zero,
      matrixPower_one, mul_one, one_mul, hsum]
    ring

theorem birth_hasDerivAt_zero (E : Environment) (x y : ℕ) :
    HasDerivAt (fun t => birth E t x y)
      (E.rate x * (delta (x + 1) y - delta x y)) 0 := by
  have h := poissonEvolution_hasDerivAt_zero (birthStep_countingProbability E)
    (E.upper + 1) x y
  have hc : E.upper + 1 ≠ 0 := ne_of_gt (by linarith [upper_pos E])
  convert h using 1
  · rfl
  · dsimp only [birthStep]
    field_simp
    ring

theorem pushBlock_hasDerivAt_zero (E : Environment) (N : ℕ) (a b : State N) :
    HasDerivAt (fun t => pushBlock E N t a b)
      (∑ c : Fin N × Fin N,
        clockRate E a c * (delta (jump a c.1 c.2) b - delta a b)) 0 := by
  have h := poissonEvolution_hasDerivAt_zero (discreteStep_countingProbability E N)
    (clockBound E N) a b
  have hc : clockBound E N ≠ 0 := (clockBound_pos E N).ne'
  convert h using 1
  · rfl
  · have hsum : (∑ c : Fin N × Fin N,
      clockRate E a c / clockBound E N * delta (jump a c.1 c.2) b) =
      (∑ c : Fin N × Fin N, clockRate E a c * delta (jump a c.1 c.2) b) /
        clockBound E N := by
      simp_rw [div_mul_eq_mul_div]
      exact (Finset.sum_div _ _ _).symm
    rw [discreteStep, hsum]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    field_simp
    ring

/-- A discrete step preserving a set has every matrix power supported there. -/
theorem matrixPower_invariant_support {α : Type*} {p : α → α → ℝ} {A : α → Prop}
    (hp : ∀ a b, A a → ¬ A b → p a b = 0) (n : ℕ)
    (a b : α) (ha : A a) (hb : ¬ A b) : matrixPower p n a b = 0 := by
  induction n generalizing a with
  | zero =>
    have hab : a ≠ b := by rintro rfl; exact hb ha
    simp [matrixPower, delta, hab]
  | succ n ih =>
    rw [matrixPower]
    trans ∑' _ : α, (0 : ℝ)
    · apply tsum_congr
      intro c
      by_cases hc : A c
      · rw [ih c hc, mul_zero]
      · rw [hp a c ha hc, zero_mul]
    · exact tsum_zero

theorem poissonEvolution_invariant_support {α : Type*} {p : α → α → ℝ} {A : α → Prop}
    (hp : ∀ a b, A a → ¬ A b → p a b = 0) (c t : ℝ)
    (a b : α) (ha : A a) (hb : ¬ A b) : poissonEvolution c p t a b = 0 := by
  unfold poissonEvolution
  simp only [matrixPower_invariant_support hp _ a b ha hb, mul_zero, tsum_zero]

end DetStructures
