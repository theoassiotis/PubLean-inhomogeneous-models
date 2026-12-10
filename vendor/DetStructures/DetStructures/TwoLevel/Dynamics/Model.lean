module
public import DetStructures.TwoLevel.Dynamics.Geometry

                                                                        
                                                                            
                                                                      
                             
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace DetStructures.TwoDynamics

abbrev Clock (n : ℕ) := Fin (n + 1) ⊕ Fin n

def move {n : ℕ} (q : Raw n) : Clock n → Raw n := Sum.elim (upperBirth q) (lowerBirth q)

def rate (E : Environment) {n : ℕ} (q : Raw n) : Clock n → ℝ :=
  Sum.elim (fun j => E.rate (q.2 j)) (fun i => E.rate (q.1 i))

def bound (E : Environment) (n : ℕ) : ℝ :=
  (Fintype.card (Clock n) + 1 : ℕ) * (E.upper + 1)

def rawStep (E : Environment) {n : ℕ} (q r : Raw n) : ℝ :=
  (delta q r + ∑ c : Clock n, ((1 - rate E q c * (E.upper + 1)⁻¹) * delta q r +
    (rate E q c * (E.upper + 1)⁻¹) * delta (move q c) r)) /
      (Fintype.card (Clock n) + 1 : ℕ)

/-- Restriction to the genuine interlacing carrier kills illegal lower births. -/
def step (E : Environment) {n : ℕ} (q r : TwoLevel n) : ℝ := rawStep E (rawState q) (rawState r)

def kernel (E : Environment) (n : ℕ) (t : ℝ) (q r : TwoLevel n) : ℝ :=
  poissonEvolution (bound E n) (step E) t q r

theorem rate_pos (E : Environment) {n : ℕ} (q : Raw n) (c : Clock n) : 0 < rate E q c := by
  cases c <;> apply E.rate_pos

theorem rate_le_upper (E : Environment) {n : ℕ} (q : Raw n) (c : Clock n) : rate E q c ≤ E.upper := by
  cases c <;> apply E.le_upper

theorem bound_pos (E : Environment) (n : ℕ) : 0 < bound E n := by
  unfold bound
  exact mul_pos (by positivity) (by linarith [E.upper_pos])

theorem rawStep_nonneg (E : Environment) {n : ℕ} (q r : Raw n) : 0 ≤ rawStep E q r := by
  have hc : 0 < E.upper + 1 := by linarith [E.upper_pos]
  unfold rawStep
  apply div_nonneg
  · apply add_nonneg (delta_nonneg q r)
    apply Finset.sum_nonneg
    intro c _
    have hp : rate E q c * (E.upper + 1)⁻¹ ≤ 1 :=
      (mul_inv_le_iff₀ hc).mpr (by linarith [rate_le_upper E q c])
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp) (delta_nonneg q r))
      (mul_nonneg (mul_nonneg (rate_pos E q c).le (inv_nonneg.mpr hc.le))
        (delta_nonneg (move q c) r))
  · positivity

theorem rawStep_countingProbability (E : Environment) {n : ℕ} (q : Raw n) :
    CountingProbability (rawStep E q) := by
  have hd (z : Raw n) : HasSum (delta z) 1 := (delta_countingProbability z).2.1.hasSum_iff.mpr
    (delta_countingProbability z).2.2
  have hi (c : Clock n) := ((hd q).mul_left (1 - rate E q c * (E.upper + 1)⁻¹)).add
    ((hd (move q c)).mul_left (rate E q c * (E.upper + 1)⁻¹))
  have hs := ((hd q).add (hasSum_sum (s := Finset.univ) (fun c _ => hi c))).div_const
    (Fintype.card (Clock n) + 1 : ℕ)
  have hs' : HasSum (rawStep E q) 1 := by
    convert hs using 1
    · rfl
    · have hn : (Fintype.card (Clock n) : ℝ) + 1 ≠ 0 := by positivity
      simp only [mul_one, sub_add_cancel, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [add_comm (1 : ℝ), div_self hn]
  exact ⟨rawStep_nonneg E q, hs'.summable, hs'.tsum_eq⟩

/-- The generator is the sum of the literal particle clocks, including blocked
upper clocks as holding events and dropping lower collision targets. -/
theorem raw_generator (E : Environment) {n : ℕ} (q r : Raw n) :
    bound E n * (rawStep E q r - delta q r) =
      ∑ c : Clock n, rate E q c * (delta (move q c) r - delta q r) := by
  have hc : E.upper + 1 ≠ 0 := ne_of_gt (by linarith [E.upper_pos])
  have hn : (Fintype.card (Clock n) : ℝ) + 1 ≠ 0 := by positivity
  have hi (c : Clock n) :
      (1 - rate E q c * (E.upper + 1)⁻¹) * delta q r +
        rate E q c * (E.upper + 1)⁻¹ * delta (move q c) r =
      delta q r + rate E q c * (delta (move q c) r - delta q r) / (E.upper + 1) := by ring
  simp only [rawStep, hi, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, bound]
  push_cast
  field_simp
  ring

private theorem injective_tsum_bound {α β : Type*} (e : α → β) (he : Function.Injective e)
    (f : α → ℝ) (g : β → ℝ) (hf : ∀ a, 0 ≤ f a) (hfg : ∀ a, f a ≤ g (e a))
    (hg : Summable g) (hgn : ∀ b, 0 ≤ g b) : Summable f ∧ (∑' a, f a) ≤ ∑' b, g b := by
  have hb (s : Finset α) : ∑ a ∈ s, f a ≤ ∑' b, g b := by
    calc
      _ ≤ ∑ a ∈ s, g (e a) := Finset.sum_le_sum (fun a _ => hfg a)
      _ = ∑ b ∈ s.image e, g b := (Finset.sum_image (fun _ _ _ _ hh => he hh)).symm
      _ ≤ ∑' b, g b := hg.sum_le_tsum _ (fun b _ => hgn b)
  have hs := summable_of_sum_le hf hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

theorem matrixPower_nonneg (E : Environment) {n : ℕ} (m : ℕ) (q r : TwoLevel n) :
    0 ≤ matrixPower (step E) m q r := by
  induction m generalizing q with
  | zero => exact delta_nonneg q r
  | succ m ih => exact tsum_nonneg (fun z => mul_nonneg
      (rawStep_nonneg E (rawState q) (rawState z)) (ih z))

theorem matrixPower_le_raw (E : Environment) {n : ℕ} (m : ℕ) (q r : TwoLevel n) :
    matrixPower (step E) m q r ≤ matrixPower (rawStep E) m (rawState q) (rawState r) := by
  induction m generalizing q with
  | zero =>
    by_cases hqr : q = r <;> simp [matrixPower, delta, (rawState_injective n).eq_iff, hqr]
  | succ m ih =>
    let g (z : Raw n) := rawStep E (rawState q) z * matrixPower (rawStep E) m z (rawState r)
    have hgn (z : Raw n) : 0 ≤ g z := mul_nonneg (rawStep_nonneg E (rawState q) z)
      ((matrixPower_countingProbability (rawStep_countingProbability E) m z).1 (rawState r))
    have hg : Summable g := Summable.of_nonneg_of_le hgn (fun z =>
      mul_le_of_le_one_right (rawStep_nonneg E (rawState q) z)
        (countingProbability_le_one (matrixPower_countingProbability
          (rawStep_countingProbability E) m z) (rawState r)))
      (rawStep_countingProbability E (rawState q)).2.1
    exact (injective_tsum_bound rawState (rawState_injective n)
      (fun z : TwoLevel n => step E q z * matrixPower (step E) m z r) g
      (fun z => mul_nonneg (rawStep_nonneg E (rawState q) (rawState z)) (matrixPower_nonneg E m z r))
      (fun z => mul_le_mul_of_nonneg_left (ih z) (rawStep_nonneg E (rawState q) (rawState z))) hg hgn).2

theorem kernel_nonneg (E : Environment) {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (q r : TwoLevel n) :
    0 ≤ kernel E n t q r := by
  have hc : 0 ≤ bound E n * t := mul_nonneg (bound_pos E n).le ht
  exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg (fun m => mul_nonneg
    (div_nonneg (pow_nonneg hc m) (Nat.cast_nonneg _)) (matrixPower_nonneg E m q r)))

theorem kernel_le_raw (E : Environment) {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (q r : TwoLevel n) :
    kernel E n t q r ≤ poissonEvolution (bound E n) (rawStep E) t (rawState q) (rawState r) := by
  have hc : 0 ≤ bound E n * t := mul_nonneg (bound_pos E n).le ht
  have hs := poissonEvolution_entry_summable (rawStep_countingProbability E)
    (bound E n) t hc (rawState q) (rawState r)
  have hn (m : ℕ) : 0 ≤ (bound E n * t) ^ m / (m.factorial : ℝ) := by positivity
  have hk : Summable (fun m => (bound E n * t) ^ m / (m.factorial : ℝ) * matrixPower (step E) m q r) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (hn m) (matrixPower_nonneg E m q r))
      (fun m => mul_le_mul_of_nonneg_left (matrixPower_le_raw E m q r) (hn m)) hs
  exact mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum
    (fun m => mul_le_mul_of_nonneg_left (matrixPower_le_raw E m q r) (hn m)) hk hs) (Real.exp_pos _).le

/-- The independently constructed killed-clock kernel has honest nonnegative,
summable rows of mass at most one. Identification with twoKernel remains separate. -/
theorem kernel_submarkov (E : Environment) {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (q : TwoLevel n) :
    Summable (kernel E n t q) ∧ (∑' r : TwoLevel n, kernel E n t q r) ≤ 1 := by
  have hc : 0 ≤ bound E n * t := mul_nonneg (bound_pos E n).le ht
  have hp := poissonEvolution_countingProbability (rawStep_countingProbability E)
    (bound E n) t hc (rawState q)
  have hh := injective_tsum_bound rawState (rawState_injective n) (kernel E n t q)
    (poissonEvolution (bound E n) (rawStep E) t (rawState q))
    (fun r => kernel_nonneg E t ht q r) (fun r => kernel_le_raw E t ht q r) hp.2.1 hp.1
  simpa only [hp.2.2] using hh

@[simp] theorem kernel_zero (E : Environment) (n : ℕ) (q r : TwoLevel n) :
    kernel E n 0 q r = delta q r := poissonEvolution_zero _ _ q r

theorem step_submarkov (E : Environment) {n : ℕ} (q : TwoLevel n) :
    (∀ r, 0 ≤ step E q r) ∧ Summable (step E q) ∧ (∑' r, step E q r) ≤ 1 := by
  have hp := rawStep_countingProbability E (rawState q)
  have hh := injective_tsum_bound rawState (rawState_injective n) (step E q)
    (rawStep E (rawState q)) (fun r => rawStep_nonneg E (rawState q) (rawState r))
    (fun _ => le_rfl) hp.2.1 hp.1
  exact ⟨fun r => rawStep_nonneg E (rawState q) (rawState r), hh.1,
    hh.2.trans_eq hp.2.2⟩

end DetStructures.TwoDynamics
