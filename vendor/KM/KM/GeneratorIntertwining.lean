module

public import KM.DoobPaths
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Generator intertwinings for the actual bounded half-line links.
The analytic differentiation below uses bounded tests, substochastic
restricted powers, and finite link support on the right. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators ENNReal
open Filter Set
namespace KM.GeneratorIntertwining

def chamberGenerator (E : BoundedPaths.Environment) (dual : Bool) {m : ℕ}
    (f : Chamber E.rates.lattice m → ℝ) (x : Chamber E.rates.lattice m) : ℝ :=
  PolynomialEigenfunction.killedGenerator E.rates dual
    (fun ν => f (HalfLineChambers.sourceOrdered E.rates E.halfLine ν))
    (HalfLineChambers.toNatOrdered E.rates E.halfLine x)

def rawGenerator (E : BoundedPaths.Environment) (dual : Bool) {m : ℕ}
    (x z : Chamber E.rates.lattice m) : ℝ :=
  chamberGenerator E dual (fun y => DetStructures.delta y z) x

namespace BoundedPoisson
open DiscreteDuality.Extended

theorem power_row_le_one {α : Type*} (p : α → α → ℝ≥0∞)
    (hp : ∀ x, (∑' y, p x y) ≤ 1) (n : ℕ) (x : α) :
    (∑' y, power p n x y) ≤ 1 := by
  induction n generalizing x with
  | zero => simp [power]
  | succ n ih =>
    simp only [power, comp]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑' y, p x y * 1 := ENNReal.tsum_le_tsum (fun y => by gcongr; exact ih y)
      _ ≤ 1 := by simpa only [mul_one] using hp x

theorem power_le_one {α : Type*} (p : α → α → ℝ≥0∞)
    (hp : ∀ x, (∑' y, p x y) ≤ 1) (n : ℕ) (x y : α) : power p n x y ≤ 1 :=
  (ENNReal.le_tsum y).trans (power_row_le_one p hp n x)

theorem ofReal_power {α : Type*} (p : α → α → ℝ) (hp0 : ∀ x y, 0 ≤ p x y)
    (hp : ∀ x, (∑' y, ENNReal.ofReal (p x y)) ≤ 1) (n : ℕ) (x y : α) :
    ENNReal.ofReal (DetStructures.matrixPower p n x y) =
      power (fun a b => ENNReal.ofReal (p a b)) n x y := by
  have hfinite (n : ℕ) (x y : α) :
      power (fun a b => ENNReal.ofReal (p a b)) n x y ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (power_le_one _ hp n x y)
  have he (n : ℕ) (x y : α) :
      (power (fun a b => ENNReal.ofReal (p a b)) n x y).toReal =
        DetStructures.matrixPower p n x y := by
    induction n generalizing x y with
    | zero => by_cases h : x = y <;> simp [power, DetStructures.matrixPower, DetStructures.delta, h]
    | succ n ih =>
      simp only [power, comp, DetStructures.matrixPower]
      rw [ENNReal.tsum_toReal_eq (fun z => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfinite n z y))]
      simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp0 _ _), ih]
  rw [← he, ENNReal.ofReal_toReal (hfinite n x y)]

theorem real_power_nonneg {α : Type*} (p : α → α → ℝ) (hp0 : ∀ x y, 0 ≤ p x y)
    (n : ℕ) (x y : α) : 0 ≤ DetStructures.matrixPower p n x y := by
  induction n generalizing x with
  | zero => simp [DetStructures.matrixPower, DetStructures.delta]; positivity
  | succ n ih => exact tsum_nonneg (fun z => mul_nonneg (hp0 _ _) (ih z))

theorem real_power_le_one {α : Type*} (p : α → α → ℝ) (hp0 : ∀ x y, 0 ≤ p x y)
    (hp : ∀ x, (∑' y, ENNReal.ofReal (p x y)) ≤ 1) (n : ℕ) (x y : α) :
    DetStructures.matrixPower p n x y ≤ 1 := by
  apply ENNReal.ofReal_le_one.mp
  rw [ofReal_power p hp0 hp]
  exact power_le_one _ hp n x y

                                                                        
                                   
theorem expSeries_hasDerivAt_zero (q : ℕ → ℝ) (C : ℝ) (hq : ∀ n, ‖q n‖ ≤ C) :
    HasDerivAt (fun v : ℝ => ∑' n : ℕ, v ^ n / (n.factorial : ℝ) * q n) (q 1) 0 := by
  let g (n : ℕ) (v : ℝ) := v ^ n / (n.factorial : ℝ) * q n
  let g' (n : ℕ) (v : ℝ) := (n : ℝ) * v ^ (n - 1) / (n.factorial : ℝ) * q n
  have hg (n : ℕ) (v : ℝ) : HasDerivAt (g n) (g' n v) v := by
    simpa only [g, g', mul_one, id_eq, Pi.pow_apply] using
      (((hasDerivAt_id v).pow n).div_const (n.factorial : ℝ)).mul_const (q n)
  have hbound (n : ℕ) (v : ℝ) (hv : v ∈ Ioo (-1 : ℝ) 1) :
      ‖g' n v‖ ≤ ((n : ℝ) / (n.factorial : ℝ)) * C := by
    have hv' : ‖v‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hv.1.le, hv.2.le⟩
    have hpow : ‖v‖ ^ (n - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hv'
    dsimp only [g']
    rw [norm_mul, norm_div, norm_mul, norm_natCast, norm_pow, norm_natCast]
    calc
      _ ≤ (n : ℝ) * 1 / (n.factorial : ℝ) * C := by gcongr; exact hq n
      _ = _ := by ring
  have hzero : Summable (fun n => g n 0) := by
    apply (hasSum_single 0 (fun n hn => ?_)).summable
    simp [g, zero_pow hn]
  have h := hasDerivAt_tsum_of_isPreconnected
    (DetStructures.factorial_deriv_summable.mul_right C)
    isOpen_Ioo (convex_Ioo (-1 : ℝ) 1).isPreconnected
    (fun n v _ => hg n v) hbound
    (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num) hzero
    (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num)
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

def coefficient {α : Type*} (p : α → α → ℝ) (f : α → ℝ) (n : ℕ) (x : α) : ℝ≥0∞ :=
  ∑' y, power (fun a b => ENNReal.ofReal (p a b)) n x y * ENNReal.ofReal (f y)

theorem coefficient_le {α : Type*} (p : α → α → ℝ)
    (hp : ∀ x, (∑' y, ENNReal.ofReal (p x y)) ≤ 1) (f : α → ℝ) (C : ℝ)
    (hf : ∀ y, f y ≤ C) (n : ℕ) (x : α) : coefficient p f n x ≤ ENNReal.ofReal C := by
  calc
    _ ≤ ∑' y, power (fun a b => ENNReal.ofReal (p a b)) n x y * ENNReal.ofReal C :=
      ENNReal.tsum_le_tsum (fun y => by gcongr; exact hf y)
    _ = (∑' y, power (fun a b => ENNReal.ofReal (p a b)) n x y) * ENNReal.ofReal C :=
      ENNReal.tsum_mul_right
    _ ≤ 1 * ENNReal.ofReal C := by gcongr; exact power_row_le_one _ hp n x
    _ = _ := one_mul _

theorem coefficient_ne_top {α : Type*} (p : α → α → ℝ)
    (hp : ∀ x, (∑' y, ENNReal.ofReal (p x y)) ≤ 1) (f : α → ℝ) (C : ℝ)
    (hf : ∀ y, f y ≤ C) (n : ℕ) (x : α) : coefficient p f n x ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (coefficient_le p hp f C hf n x)

def action {α : Type*} (p : α → α → ℝ) (c : ℝ) (f : α → ℝ) (t : ℝ) (x : α) : ℝ :=
  Real.exp (-c * t) * ∑' n : ℕ, (c * t) ^ n / (n.factorial : ℝ) * (coefficient p f n x).toReal

theorem action_hasDerivAt_zero {α : Type*} (p : α → α → ℝ)
    (hp0 : ∀ x y, 0 ≤ p x y) (hp : ∀ x, (∑' y, ENNReal.ofReal (p x y)) ≤ 1)
    (f : α → ℝ) (hf0 : ∀ y, 0 ≤ f y) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ y, f y ≤ C)
    (c : ℝ) (x : α) :
    HasDerivAt (fun t => action p c f t x) (c * ((∑' y, p x y * f y) - f x)) 0 := by
  let q (n : ℕ) := (coefficient p f n x).toReal
  have hq (n : ℕ) : ‖q n‖ ≤ C := by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_le_toReal (coefficient_ne_top p hp f C hf n x)
      ENNReal.ofReal_ne_top).mpr (coefficient_le p hp f C hf n x) |>.trans_eq
        (ENNReal.toReal_ofReal hC)
  have hout : HasDerivAt (fun v : ℝ => ∑' n : ℕ, v ^ n / (n.factorial : ℝ) * q n)
      (q 1) (c * 0) := by simpa only [mul_zero] using expSeries_hasDerivAt_zero q C hq
  have h := hout.comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul c)
  have he := ((hasDerivAt_id (0 : ℝ)).const_mul (-c)).exp
  have hprod := he.mul h
  have hq0 : q 0 = f x := by simp [q, coefficient, power, hf0 x]
  have hq1 : q 1 = ∑' y, p x y * f y := by
    simp only [q, coefficient, power, comp]
    simp only [mul_ite, mul_one, mul_zero, tsum_ite_eq]
    rw [ENNReal.tsum_toReal_eq (fun y => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp0 _ _), ENNReal.toReal_ofReal (hf0 _)]
  have hsum : (∑' n : ℕ, (0 : ℝ) ^ n / (n.factorial : ℝ) * q n) = q 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  convert hprod using 1
  · funext t
    rfl
  · simp only [Function.comp_apply, id_eq, mul_zero, Real.exp_zero, mul_one, one_mul, hsum]
    rw [hq0, hq1]
    ring

theorem coefficient_delta {α : Type*} (p : α → α → ℝ) (hp0 : ∀ x y, 0 ≤ p x y)
    (hp : ∀ x, (∑' y, ENNReal.ofReal (p x y)) ≤ 1) (n : ℕ) (x z : α) :
    (coefficient p (fun y => DetStructures.delta y z) n x).toReal =
      DetStructures.matrixPower p n x z := by
  have hd (y : α) : ENNReal.ofReal (DetStructures.delta y z) = if y = z then 1 else 0 := by
    by_cases h : y = z <;> simp [DetStructures.delta, h]
  simp only [coefficient, hd, mul_ite, mul_one, mul_zero, tsum_ite_eq]
  have he := congrArg ENNReal.toReal (ofReal_power p hp0 hp n x z)
  simpa only [ENNReal.toReal_ofReal (real_power_nonneg p hp0 n x z)] using he.symm

theorem poisson_hasDerivAt_zero {α : Type*} (p : α → α → ℝ) (hp0 : ∀ x y, 0 ≤ p x y)
    (hp : ∀ x, (∑' y, ENNReal.ofReal (p x y)) ≤ 1) (c : ℝ) (x z : α) :
    HasDerivAt (fun t => DetStructures.poissonEvolution c p t x z)
      (c * (p x z - DetStructures.delta x z)) 0 := by
  have hf0 (y : α) : 0 ≤ DetStructures.delta y z := by
    simp only [DetStructures.delta]
    split_ifs <;> norm_num
  have hf1 (y : α) : DetStructures.delta y z ≤ 1 := by
    simp only [DetStructures.delta]
    split_ifs <;> norm_num
  have h := action_hasDerivAt_zero p hp0 hp _ hf0 1 zero_le_one hf1 c x
  simp only [action, coefficient_delta p hp0 hp, DetStructures.poissonEvolution] at h ⊢
  simpa only [DetStructures.delta, mul_ite, mul_one, mul_zero, tsum_ite_eq] using h

theorem series_summable (q : ℕ → ℝ) (C v : ℝ) (hv : 0 ≤ v)
    (hq0 : ∀ n, 0 ≤ q n) (hq : ∀ n, q n ≤ C) :
    Summable (fun n : ℕ => v ^ n / (n.factorial : ℝ) * q n) := by
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (hq0 n)) (fun n => ?_)
    ((NormedSpace.expSeries_div_summable v).mul_right C)
  gcongr
  exact hq n

theorem ofReal_poisson {α : Type*} (p : α → α → ℝ) (hp0 : ∀ x y, 0 ≤ p x y)
    (hp : ∀ x, (∑' y, ENNReal.ofReal (p x y)) ≤ 1)
    (c t : ℝ) (hct : 0 ≤ c * t) (x y : α) :
    ENNReal.ofReal (DetStructures.poissonEvolution c p t x y) =
      ENNReal.ofReal (Real.exp (-c * t)) *
        ∑' n : ℕ, ENNReal.ofReal ((c * t) ^ n / (n.factorial : ℝ)) *
          power (fun a b => ENNReal.ofReal (p a b)) n x y := by
  rw [DetStructures.poissonEvolution, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (by positivity) (real_power_nonneg p hp0 n x y))
      (series_summable _ 1 (c * t) hct (fun n => real_power_nonneg p hp0 n x y)
        (fun n => real_power_le_one p hp0 hp n x y))]
  congr 1
  apply tsum_congr
  intro n
  rw [ENNReal.ofReal_mul (by positivity), ofReal_power p hp0 hp]

theorem coefficient_toReal_le {α : Type*} (p : α → α → ℝ)
    (hp : ∀ x, (∑' y, ENNReal.ofReal (p x y)) ≤ 1) (f : α → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hf : ∀ y, f y ≤ C) (n : ℕ) (x : α) :
    (coefficient p f n x).toReal ≤ C := by
  have h := (ENNReal.toReal_le_toReal (coefficient_ne_top p hp f C hf n x)
    ENNReal.ofReal_ne_top).mpr (coefficient_le p hp f C hf n x)
  simpa only [ENNReal.toReal_ofReal hC] using h

/-- The bounded-test analytic series equals the genuine positive-kernel
action. Every interchange is Tonelli in `ℝ≥0∞`, with finiteness already proved. -/
theorem ofReal_action {α : Type*} (p : α → α → ℝ) (hp0 : ∀ x y, 0 ≤ p x y)
    (hp : ∀ x, (∑' y, ENNReal.ofReal (p x y)) ≤ 1)
    (f : α → ℝ) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ y, f y ≤ C)
    (c t : ℝ) (hct : 0 ≤ c * t) (x : α) :
    ENNReal.ofReal (action p c f t x) =
      ∑' y, ENNReal.ofReal (DetStructures.poissonEvolution c p t x y) * ENNReal.ofReal (f y) := by
  rw [action, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      (series_summable _ C (c * t) hct (fun _ => ENNReal.toReal_nonneg)
        (fun n => coefficient_toReal_le p hp f C hC hf n x))]
  have hterm (n : ℕ) :
      ENNReal.ofReal ((c * t) ^ n / (n.factorial : ℝ) * (coefficient p f n x).toReal) =
        ENNReal.ofReal ((c * t) ^ n / (n.factorial : ℝ)) * coefficient p f n x := by
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal (coefficient_ne_top p hp f C hf n x)]
  simp_rw [hterm]
  simp only [coefficient]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro y
  rw [ofReal_poisson p hp0 hp c t hct]
  simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, mul_assoc]

theorem poisson_nonneg {α : Type*} (p : α → α → ℝ) (hp0 : ∀ x y, 0 ≤ p x y)
    (c t : ℝ) (hct : 0 ≤ c * t) (x y : α) :
    0 ≤ DetStructures.poissonEvolution c p t x y := by
  exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg (fun n =>
    mul_nonneg (by positivity) (real_power_nonneg p hp0 n x y)))

/-- Differentiating an actual positive-kernel intertwining is justified
when the fixed-target test is bounded and the fixed-source link is finitely
supported. No generator commutation is assumed. -/
theorem generator_intertwining {α β : Type*} (p : α → α → ℝ) (q : β → β → ℝ)
    (hp0 : ∀ x y, 0 ≤ p x y) (hq0 : ∀ x y, 0 ≤ q x y)
    (hp : ∀ x, (∑' y, ENNReal.ofReal (p x y)) ≤ 1)
    (hq : ∀ x, (∑' y, ENNReal.ofReal (q x y)) ≤ 1)
    (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (L : α → β → ℝ)
    (hL0 : ∀ x y, 0 ≤ L x y) (x : α) (z : β) (C : ℝ) (hC : 0 ≤ C)
    (hLC : ∀ y, L y z ≤ C) (s : Finset β) (hLs : ∀ y ∉ s, L x y = 0)
    (hI : ∀ t : ℝ, 0 ≤ t →
      (∑' y, ENNReal.ofReal (DetStructures.poissonEvolution c p t x y) * ENNReal.ofReal (L y z)) =
        ∑' y, ENNReal.ofReal (L x y) * ENNReal.ofReal (DetStructures.poissonEvolution d q t y z)) :
    c * ((∑' y, p x y * L y z) - L x z) =
      ∑' y, L x y * (d * (q y z - DetStructures.delta y z)) := by
  let F (t : ℝ) := action p c (fun y => L y z) t x
  let H (t : ℝ) := ∑ y ∈ s, L x y * DetStructures.poissonEvolution d q t y z
  have hF := action_hasDerivAt_zero p hp0 hp (fun y => L y z) (fun y => hL0 y z)
    C hC hLC c x
  have hH : HasDerivAt H (∑ y ∈ s, L x y * (d * (q y z - DetStructures.delta y z))) 0 := by
    exact HasDerivAt.fun_sum (u := s)
      (fun y _ => (poisson_hasDerivAt_zero q hq0 hq d y z).const_mul (L x y))
  have heq (t : ℝ) (ht : 0 ≤ t) : F t = H t := by
    apply (ENNReal.ofReal_eq_ofReal_iff
      (mul_nonneg (Real.exp_pos _).le (tsum_nonneg (fun n => mul_nonneg
        (by positivity) ENNReal.toReal_nonneg)))
      (Finset.sum_nonneg (fun y _ => mul_nonneg (hL0 x y)
        (poisson_nonneg q hq0 d t (mul_nonneg hd ht) y z)))).mp
    change ENNReal.ofReal (action p c (fun y => L y z) t x) = ENNReal.ofReal (H t)
    rw [ofReal_action p hp0 hp _ C hC hLC c t (mul_nonneg hc ht), hI t ht]
    unfold H
    rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg (hL0 x y)
      (poisson_nonneg q hq0 d t (mul_nonneg hd ht) y z))]
    rw [tsum_eq_sum (s := s) (fun y hy => by rw [hLs y hy, ENNReal.ofReal_zero, zero_mul])]
    apply Finset.sum_congr rfl
    intro y _
    exact (ENNReal.ofReal_mul (hL0 x y)).symm
  have hHF : HasDerivWithinAt F (∑ y ∈ s, L x y * (d * (q y z - DetStructures.delta y z)))
      (Ici 0) 0 := hH.hasDerivWithinAt.congr (fun t ht => heq t ht) (heq 0 le_rfl)
  have he := UniqueDiffWithinAt.eq_deriv (Ici (0 : ℝ)) (uniqueDiffWithinAt_Ici 0)
    hF.hasDerivWithinAt hHF
  exact he.trans (tsum_eq_sum (s := s) (fun y hy => by rw [hLs y hy, zero_mul])).symm

end BoundedPoisson

theorem rawStep_nonneg (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (x y : Chamber E.rates.lattice (n + 1)) : 0 ≤ DoobPaths.rawStep E dual n x y :=
  BoundedNoncolliding.holding_nonneg E dual _ _

/-- The actual source-row restriction loses mass rather than redistributing
it. Its substochastic bound follows from the full holding probability row. -/
theorem rawStep_row_le_one (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (x : Chamber E.rates.lattice (n + 1)) :
    (∑' y, ENNReal.ofReal (DoobPaths.rawStep E dual n x y)) ≤ 1 := by
  have hinj : Function.Injective (@BoundedKarlinMcGregor.sourceRow E n) := by
    intro a b h
    apply (DoobPaths.sourceSafeEquiv E n).injective
    apply Subtype.ext
    simpa only [DoobPaths.sourceSafeEquiv_val] using h
  have hp := BoundedNoncolliding.holding_countingProbability E dual
    (BoundedKarlinMcGregor.sourceRow E x)
  calc
    _ ≤ ∑' y : BoundedNoncolliding.Row n,
        ENNReal.ofReal (BoundedNoncolliding.holding E dual
          (BoundedKarlinMcGregor.sourceRow E x) y) :=
      ENNReal.tsum_comp_le_tsum_of_injective hinj _
    _ = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hp.1 hp.2.1, hp.2.2, ENNReal.ofReal_one]

#print axioms BoundedPoisson.action_hasDerivAt_zero
#print axioms BoundedPoisson.ofReal_action
#print axioms BoundedPoisson.generator_intertwining

end KM.GeneratorIntertwining

namespace KM.GeneratorIntertwining
open PolynomialEigenfunction

theorem natRawStep_action (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (x : LinkIntertwining.NatOrdered (n + 1)) (f : LinkIntertwining.NatOrdered (n + 1) → ℝ) :
    BoundedNoncolliding.jointClock E n * ((∑' y, DoobPaths.natRawStep E dual n x y * f y) - f x) =
      PolynomialEigenfunction.killedGenerator E.rates dual f x := by
  let b := fun i : Fin (n + 1) => (activeRates E.rates dual).birth (x.val i)
  let d := fun i : Fin (n + 1) => (activeRates E.rates dual).death (x.val i)
  let H := chamberExtension f
  let D := fun i : Fin (n + 1) => if x.val i = 0 then 0 else H (downRow x.val i)
  let a := fun i : Fin (n + 1) =>
    (b i / E.clock) * H (upRow x.val i) + (d i / E.clock) * D i +
      (1 - (b i + d i) / E.clock) * f x
  have hi (i : Fin (n + 1)) : HasSum (fun y : LinkIntertwining.NatOrdered (n + 1) =>
      ((b i / E.clock) * DetStructures.delta (upRow x.val i) y.val +
        (d i / E.clock) * (if x.val i = 0 then 0 else DetStructures.delta (downRow x.val i) y.val) +
        (1 - (b i + d i) / E.clock) * DetStructures.delta x.val y.val) * f y) (a i) := by
    have hd : HasSum (fun y : LinkIntertwining.NatOrdered (n + 1) =>
        (if x.val i = 0 then 0 else DetStructures.delta (downRow x.val i) y.val) * f y) (D i) := by
      by_cases hx : x.val i = 0
      · simp only [hx, ite_true, zero_mul, D]
        exact hasSum_zero
      · simpa only [hx, ite_false, D] using DoobPaths.rowDelta_hasSum (downRow x.val i) f
    have hx : HasSum (fun y : LinkIntertwining.NatOrdered (n + 1) =>
        DetStructures.delta x.val y.val * f y) (f x) := by
      simpa only [chamberExtension_apply] using DoobPaths.rowDelta_hasSum x.val f
    have hu := DoobPaths.rowDelta_hasSum (upRow x.val i) f
    convert (((hu.mul_left (b i / E.clock)).add (hd.mul_left (d i / E.clock))).add
      (hx.mul_left (1 - (b i + d i) / E.clock))) using 1
    funext y
    ring
  have hs : HasSum (fun y => DoobPaths.natRawStep E dual n x y * f y)
      ((∑ i : Fin (n + 1), a i) / (n + 1 : ℕ)) := by
    convert (hasSum_sum (s := Finset.univ) (fun i _ => hi i)).div_const (n + 1 : ℕ) using 1
    funext y
    dsimp [DoobPaths.natRawStep, b, d]
    rw [div_mul_eq_mul_div, Finset.sum_mul]
  have hlocal (i : Fin (n + 1)) :
      b i * (H (upRow x.val i) - f x) + d i * (D i - f x) = E.clock * (a i - f x) := by
    dsimp [a]
    field_simp [E.clock_pos.ne']
    ring
  have hgen : PolynomialEigenfunction.killedGenerator E.rates dual f x =
      E.clock * ((∑ i : Fin (n + 1), a i) - (n + 1 : ℕ) * f x) := by
    change (∑ i : Fin (n + 1), (b i * (H (upRow x.val i) - H x.val) +
      d i * (D i - H x.val))) = _
    rw [show H x.val = f x from chamberExtension_apply f x]
    simp_rw [hlocal]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp
  rw [hs.tsum_eq, hgen]
  dsimp [BoundedNoncolliding.jointClock]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp

end KM.GeneratorIntertwining

namespace KM.GeneratorIntertwining

theorem rawStep_sourceOrdered (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (x y : LinkIntertwining.NatOrdered (n + 1)) :
    DoobPaths.rawStep E dual n (HalfLineChambers.sourceOrdered E.rates E.halfLine x)
      (HalfLineChambers.sourceOrdered E.rates E.halfLine y) = DoobPaths.natRawStep E dual n x y := by
  change BoundedNoncolliding.holding E dual (DoobPaths.liveRow x.val) (DoobPaths.liveRow y.val) = _
  exact (DoobPaths.natRawStep_eq_holding E dual n x y).symm

theorem rawStep_action (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (x : Chamber E.rates.lattice (n + 1)) (f : Chamber E.rates.lattice (n + 1) → ℝ) :
    BoundedNoncolliding.jointClock E n * ((∑' y, DoobPaths.rawStep E dual n x y * f y) - f x) =
      chamberGenerator E dual f x := by
  let ν := HalfLineChambers.toNatOrdered E.rates E.halfLine x
  let F := fun μ => f (HalfLineChambers.sourceOrdered E.rates E.halfLine μ)
  have hsum : (∑' y, DoobPaths.rawStep E dual n x y * f y) =
      ∑' μ, DoobPaths.natRawStep E dual n ν μ * F μ := by
    rw [← (HalfLineChambers.sourceOrderedEquiv E.rates E.halfLine (n + 1)).tsum_eq]
    apply tsum_congr
    intro μ
    rw [← rawStep_sourceOrdered E dual n ν μ]
    simp only [ν, F, HalfLineChambers.sourceOrdered_toNatOrdered]
    rfl
  have hfx : F ν = f x := by simp only [F, ν, HalfLineChambers.sourceOrdered_toNatOrdered]
  rw [hsum, ← hfx]
  exact natRawStep_action E dual n ν F

theorem rawGenerator_eq (E : BoundedPaths.Environment) (dual : Bool) (n : ℕ)
    (x z : Chamber E.rates.lattice (n + 1)) :
    rawGenerator E dual x z = BoundedNoncolliding.jointClock E n *
      (DoobPaths.rawStep E dual n x z - DetStructures.delta x z) := by
  rw [rawGenerator, ← rawStep_action E dual n x]
  simp [DetStructures.delta, mul_ite]

@[simp] theorem chamberGenerator_empty (E : BoundedPaths.Environment) (dual : Bool)
    (f : Chamber E.rates.lattice 0 → ℝ) (x : Chamber E.rates.lattice 0) :
    chamberGenerator E dual f x = 0 := by
  simp [chamberGenerator, PolynomialEigenfunction.killedGenerator, PolynomialEigenfunction.generator]

@[simp] theorem rawGenerator_empty (E : BoundedPaths.Environment) (dual : Bool)
    (x z : Chamber E.rates.lattice 0) : rawGenerator E dual x z = 0 := by
  simp [rawGenerator]

theorem commutation_of_bounded_link (E : BoundedPaths.Environment) (upper lower : Bool)
    (m n : ℕ) (L : Chamber E.rates.lattice (m + 1) → Chamber E.rates.lattice (n + 1) → ℝ)
    (hL0 : ∀ x y, 0 ≤ L x y)
    (x : Chamber E.rates.lattice (m + 1)) (z : Chamber E.rates.lattice (n + 1))
    (C : ℝ) (hC : 0 ≤ C) (hLC : ∀ y, L y z ≤ C)
    (s : Finset (Chamber E.rates.lattice (n + 1))) (hLs : ∀ y ∉ s, L x y = 0)
    (hI : ∀ t : ℝ, 0 ≤ t →
      (∑' y, ENNReal.ofReal (kmDet E.rates upper t x y) * ENNReal.ofReal (L y z)) =
        ∑' y, ENNReal.ofReal (L x y) * ENNReal.ofReal (kmDet E.rates lower t y z)) :
    (∑' y, L x y * rawGenerator E lower y z) = chamberGenerator E upper (fun y => L y z) x := by
  have h := BoundedPoisson.generator_intertwining (DoobPaths.rawStep E upper m)
    (DoobPaths.rawStep E lower n) (rawStep_nonneg E upper m) (rawStep_nonneg E lower n)
    (rawStep_row_le_one E upper m) (rawStep_row_le_one E lower n)
    (BoundedNoncolliding.jointClock E m) (BoundedNoncolliding.jointClock E n)
    (BoundedNoncolliding.jointClock_pos E m).le (BoundedNoncolliding.jointClock_pos E n).le
    L hL0 x z C hC hLC s hLs (fun t ht => by
      simpa only [DoobPaths.rawPoisson_eq_kmDet E upper m t ht,
        DoobPaths.rawPoisson_eq_kmDet E lower n t ht] using hI t ht)
  rw [rawStep_action E upper m x] at h
  simp only [← rawGenerator_eq E lower n] at h
  exact h.symm

end KM.GeneratorIntertwining

namespace KM.GeneratorIntertwining

theorem up_generator (E : BoundedPaths.Environment) (n : ℕ)
    (x : Chamber E.rates.lattice (n + 1)) (z : Chamber E.rates.lattice n) :
    (∑' y, linkUp E.rates x y * rawGenerator E true y z) =
      chamberGenerator E false (fun w => linkUp E.rates w z) x := by
  cases n with
  | zero =>
    simp only [rawGenerator_empty, mul_zero, tsum_zero]
    symm
    have hlink : (fun w : Chamber E.rates.lattice 1 => linkUp E.rates w z) = (fun _ => 1) := by
      funext w
      simp [linkUp, InterlacesUp]
    rw [hlink]
    have hh := PolynomialEigenfunction.actualHarmonic_killedGenerator_zero E.positive E.halfLine false 0
      (HalfLineChambers.toNatOrdered E.rates E.halfLine x)
    have he : PolynomialEigenfunction.actualHarmonic E.rates E.halfLine false 0 = (fun _ => 1) := by
      funext ν
      simp [PolynomialEigenfunction.actualHarmonic]
    rw [he] at hh
    exact hh
  | succ n =>
    let C : ℝ := ∏ i : Fin (n + 1), dualWeight E.rates (z.val i).val
    have hC : 0 ≤ C := Finset.prod_nonneg (fun i _ => (E.positive.dualWeight_pos (z.val i).property).le)
    refine commutation_of_bounded_link E false true (n + 1) n
      (fun a b => linkUp E.rates a b) (UpIntertwining.linkUp_nonneg E.rates E.positive)
      x z C hC ?_ (RecursiveHarmonic.interlacesUp_finite E.halfLine x).toFinset ?_ ?_
    · intro y
      change (if InterlacesUp z y then C else 0) ≤ C
      split_ifs
      · exact le_rfl
      · exact hC
    · intro y hy
      have hh : ¬ InterlacesUp y x := by simpa using hy
      simp [linkUp, hh]
    · intro t ht
      exact (UpIntertwining.bounded_intertwinings E).1 (n + 1) t ht x z

theorem same_generator (E : BoundedPaths.Environment) (n : ℕ)
    (x z : Chamber E.rates.lattice n) :
    (∑' y, linkSame E.rates x y * rawGenerator E false y z) =
      chamberGenerator E true (fun w => linkSame E.rates w z) x := by
  cases n with
  | zero => simp
  | succ n =>
    let C : ℝ := ∏ i : Fin (n + 1), weight E.rates (z.val i).val
    have hC : 0 ≤ C := Finset.prod_nonneg (fun i _ => (E.positive.weight_pos (z.val i).property).le)
    refine commutation_of_bounded_link E true false n n
      (fun a b => linkSame E.rates a b) (LinkIntertwining.linkSame_nonneg E.rates E.positive)
      x z C hC ?_ (RecursiveHarmonic.interlacesSame_finite E.halfLine x).toFinset ?_ ?_
    · intro y
      change (if InterlacesSame z y then C else 0) ≤ C
      split_ifs
      · exact le_rfl
      · exact hC
    · intro y hy
      have hh : ¬ InterlacesSame y x := by simpa using hy
      simp [linkSame, hh]
    · intro t ht
      exact (UpIntertwining.bounded_intertwinings E).2 (n + 1) t ht x z

#print axioms up_generator
#print axioms same_generator
end KM.GeneratorIntertwining

namespace KM.GeneratorIntertwining

theorem up_generator_hasSum (E : BoundedPaths.Environment) (n : ℕ)
    (x : Chamber E.rates.lattice (n + 1)) (z : Chamber E.rates.lattice n) :
    HasSum (fun y => linkUp E.rates x y * rawGenerator E true y z)
      (chamberGenerator E false (fun w => linkUp E.rates w z) x) := by
  exact (RecursiveHarmonic.up_summable E.halfLine x (fun y => rawGenerator E true y z)).hasSum_iff.mpr
    (up_generator E n x z)

theorem same_generator_hasSum (E : BoundedPaths.Environment) (n : ℕ)
    (x z : Chamber E.rates.lattice n) :
    HasSum (fun y => linkSame E.rates x y * rawGenerator E false y z)
      (chamberGenerator E true (fun w => linkSame E.rates w z) x) := by
  exact (RecursiveHarmonic.same_summable E.halfLine x (fun y => rawGenerator E false y z)).hasSum_iff.mpr
    (same_generator E n x z)

theorem chamberGenerator_sourceOrdered (E : BoundedPaths.Environment) (dual : Bool) {m : ℕ}
    (f : Chamber E.rates.lattice m → ℝ) (ν : LinkIntertwining.NatOrdered m) :
    chamberGenerator E dual f (HalfLineChambers.sourceOrdered E.rates E.halfLine ν) =
      PolynomialEigenfunction.killedGenerator E.rates dual
        (fun ρ => f (HalfLineChambers.sourceOrdered E.rates E.halfLine ρ)) ν := by
  simp only [chamberGenerator, HalfLineChambers.toNatOrdered_sourceOrdered]

theorem rawGenerator_sourceOrdered (E : BoundedPaths.Environment) (dual : Bool) {m : ℕ}
    (ν μ : LinkIntertwining.NatOrdered m) :
    rawGenerator E dual (HalfLineChambers.sourceOrdered E.rates E.halfLine ν)
      (HalfLineChambers.sourceOrdered E.rates E.halfLine μ) =
      PolynomialEigenfunction.killedGenerator E.rates dual (fun ρ => DetStructures.delta ρ μ) ν := by
  rw [rawGenerator, chamberGenerator_sourceOrdered]
  congr 1
  funext ρ
  simp only [DetStructures.delta, (HalfLineChambers.sourceOrdered_bijective E.rates E.halfLine m).1.eq_iff]
  by_cases h : ρ = μ <;> simp [h]

#print axioms up_generator_hasSum
#print axioms same_generator_hasSum
#print axioms rawGenerator_sourceOrdered
end KM.GeneratorIntertwining
