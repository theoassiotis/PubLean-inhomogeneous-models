module

public import DetStructures.Uniformization
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Conditional algebra for the bounded-rate route to source Lemma 2.1
and Remark 2.17. A one-step duality identity is an explicit hypothesis here;
this module does not supply that identity for a birth--death holding matrix,
or identify a Poisson kernel with the full natural-boundary source kernel.
All changes of order in the extended-nonnegative part use Tonelli. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped ENNReal BigOperators
namespace KM.DiscreteDuality

namespace Extended

/-- Composition of counting kernels; no finiteness is needed. -/
def comp {α β γ : Type*} (p : α → β → ℝ≥0∞) (q : β → γ → ℝ≥0∞) :
    α → γ → ℝ≥0∞ := fun x y => ∑' z, p x z * q z y

/-- Literal countable powers, with the same orientation as
`DetStructures.matrixPower`. -/
def power {α : Type*} (p : α → α → ℝ≥0∞) : ℕ → α → α → ℝ≥0∞
  | 0 => fun x y => if x = y then 1 else 0
  | n + 1 => comp p (power p n)

theorem comp_assoc {α β γ δ : Type*} (p : α → β → ℝ≥0∞)
    (q : β → γ → ℝ≥0∞) (r : γ → δ → ℝ≥0∞) :
    comp (comp p q) r = comp p (comp q r) := by
  funext x y
  simp only [comp, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  simp only [mul_assoc, ENNReal.tsum_mul_left]

@[simp] theorem comp_power_zero {α : Type*} (p : α → α → ℝ≥0∞) :
    comp p (power p 0) = p := by
  classical
  funext x y
  simp [comp, power, mul_ite]

@[simp] theorem power_zero_comp {α : Type*} (p : α → α → ℝ≥0∞) :
    comp (power p 0) p = p := by
  classical
  funext x y
  simp [comp, power, ite_mul]

theorem power_succ_right {α : Type*} (p : α → α → ℝ≥0∞) (n : ℕ) :
    power p (n + 1) = comp (power p n) p := by
  induction n with
  | zero =>
    change comp p (power p 0) = comp (power p 0) p
    rw [comp_power_zero, power_zero_comp]
  | succ n ih =>
    change comp p (power p (n + 1)) = comp (comp p (power p n)) p
    rw [ih, comp_assoc]

/-- A checked one-step duality relation propagates to every discrete power.
This even holds for arbitrary extended-nonnegative kernels, so in particular
for substochastic ones; no mass or finiteness hypothesis is hidden. -/
theorem power_duality {α β : Type*} (p : α → α → ℝ≥0∞)
    (q : β → β → ℝ≥0∞) (H : α → β → ℝ≥0∞)
    (hstep : ∀ x y, (∑' z, p x z * H z y) = ∑' z, q y z * H x z)
    (n : ℕ) (x : α) (y : β) :
    (∑' z, power p n x z * H z y) = ∑' z, power q n y z * H x z := by
  classical
  induction n generalizing x y with
  | zero => simp [power, ite_mul]
  | succ n ih =>
    calc
      (∑' z, power p (n + 1) x z * H z y) =
          ∑' a, p x a * (∑' z, power p n a z * H z y) := by
        change comp (comp p (power p n)) H x y = comp p (comp (power p n) H) x y
        rw [comp_assoc]
      _ = ∑' a, p x a * (∑' b, power q n y b * H a b) := by simp_rw [ih]
      _ = ∑' b, power q n y b * (∑' a, p x a * H a b) := by
        simp_rw [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        apply tsum_congr
        intro b
        apply tsum_congr
        intro a
        ac_rfl
      _ = ∑' b, power q n y b * (∑' z, q b z * H x z) := by simp_rw [hstep]
      _ = ∑' z, power q (n + 1) y z * H x z := by
        rw [power_succ_right]
        change comp (power q n) (comp q (fun (z : β) (_ : Unit) => H x z)) y () =
          comp (comp (power q n) q) (fun (z : β) (_ : Unit) => H x z) y ()
        rw [comp_assoc]

/-- Common mixtures preserve duality, without any finiteness requirement. -/
theorem mixture_duality {ι α β : Type*} (w : ι → ℝ≥0∞)
    (p : ι → α → α → ℝ≥0∞) (q : ι → β → β → ℝ≥0∞)
    (H : α → β → ℝ≥0∞)
    (h : ∀ i x y, (∑' z, p i x z * H z y) = ∑' z, q i y z * H x z)
    (x : α) (y : β) :
    (∑' z, (∑' i, w i * p i x z) * H z y) =
      ∑' z, (∑' i, w i * q i y z) * H x z := by
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left, h]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]

end Extended

/-- A bounded nonnegative test function is integrable against a stochastic row. -/
theorem weighted_summable {α : Type*} {f g : α → ℝ}
    (hf : DetStructures.CountingProbability f) (hg0 : ∀ z, 0 ≤ g z)
    (hg1 : ∀ z, g z ≤ 1) : Summable (fun z => f z * g z) :=
  Summable.of_nonneg_of_le (fun z => mul_nonneg (hf.1 z) (hg0 z))
    (fun z => mul_le_of_le_one_right (hf.1 z) (hg1 z)) hf.2.1

/-- Explicit bridge of weighted real sums to extended-nonnegative sums. -/
theorem ofReal_weighted_tsum {α : Type*} {f g : α → ℝ}
    (hf : DetStructures.CountingProbability f) (hg0 : ∀ z, 0 ≤ g z)
    (hg1 : ∀ z, g z ≤ 1) :
    ENNReal.ofReal (∑' z, f z * g z) =
      ∑' z, ENNReal.ofReal (f z) * ENNReal.ofReal (g z) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (hf.1 z) (hg0 z))
    (weighted_summable hf hg0 hg1)]
  simp_rw [ENNReal.ofReal_mul (hf.1 _)]

                                                                    
                                                                        
theorem ofReal_matrixPower {α : Type*} {p : α → α → ℝ}
    (hp : ∀ x, DetStructures.CountingProbability (p x)) (n : ℕ) (x y : α) :
    ENNReal.ofReal (DetStructures.matrixPower p n x y) =
      Extended.power (fun a b => ENNReal.ofReal (p a b)) n x y := by
  classical
  induction n generalizing x y with
  | zero =>
    simp only [DetStructures.matrixPower, DetStructures.delta, Extended.power]
    split_ifs <;> simp
  | succ n ih =>
    change ENNReal.ofReal (∑' z, p x z * DetStructures.matrixPower p n z y) = _
    rw [ofReal_weighted_tsum (hp x)
      (fun z => (DetStructures.matrixPower_countingProbability hp n z).1 y)
      (fun z => DetStructures.countingProbability_le_one
        (DetStructures.matrixPower_countingProbability hp n z) y)]
    simp only [Extended.power, Extended.comp, ih]

/-- One-step real duality lifts to every discrete power of the actual
stochastic matrices. The hypotheses are ordinary rows and a bounded kernel,
not a source semigroup-duality assumption. -/
theorem matrixPower_duality {α β : Type*} {p : α → α → ℝ} {q : β → β → ℝ}
    {H : α → β → ℝ}
    (hp : ∀ x, DetStructures.CountingProbability (p x))
    (hq : ∀ y, DetStructures.CountingProbability (q y))
    (hH0 : ∀ x y, 0 ≤ H x y) (hH1 : ∀ x y, H x y ≤ 1)
    (hstep : ∀ x y, (∑' z, p x z * H z y) = ∑' z, q y z * H x z)
    (n : ℕ) (x : α) (y : β) :
    (∑' z, DetStructures.matrixPower p n x z * H z y) =
      ∑' z, DetStructures.matrixPower q n y z * H x z := by
  have hext (a : α) (b : β) :
      (∑' z, ENNReal.ofReal (p a z) * ENNReal.ofReal (H z b)) =
        ∑' z, ENNReal.ofReal (q b z) * ENNReal.ofReal (H a z) := by
    rw [← ofReal_weighted_tsum (hp a) (fun z => hH0 z b) (fun z => hH1 z b),
      ← ofReal_weighted_tsum (hq b) (hH0 a) (hH1 a), hstep]
  apply (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg (fun z => mul_nonneg
      ((DetStructures.matrixPower_countingProbability hp n x).1 z) (hH0 z y)))
    (tsum_nonneg (fun z => mul_nonneg
      ((DetStructures.matrixPower_countingProbability hq n y).1 z) (hH0 x z)))).mp
  rw [ofReal_weighted_tsum (DetStructures.matrixPower_countingProbability hp n x)
      (fun z => hH0 z y) (fun z => hH1 z y),
    ofReal_weighted_tsum (DetStructures.matrixPower_countingProbability hq n y)
      (hH0 x) (hH1 x)]
  simp_rw [ofReal_matrixPower hp, ofReal_matrixPower hq]
  exact Extended.power_duality _ _ _ hext n x y

/-- Probability mixtures of bounded-kernel dual pairs are dual.
Every real-valued sum is justified by an explicit stochastic-row bound. -/
theorem mixture_duality {ι α β : Type*} {w : ι → ℝ}
    {p : ι → α → α → ℝ} {q : ι → β → β → ℝ} {H : α → β → ℝ}
    (hw : DetStructures.CountingProbability w)
    (hp : ∀ i x, DetStructures.CountingProbability (p i x))
    (hq : ∀ i y, DetStructures.CountingProbability (q i y))
    (hH0 : ∀ x y, 0 ≤ H x y) (hH1 : ∀ x y, H x y ≤ 1)
    (hdual : ∀ i x y, (∑' z, p i x z * H z y) = ∑' z, q i y z * H x z)
    (x : α) (y : β) :
    (∑' z, (∑' i, w i * p i x z) * H z y) =
      ∑' z, (∑' i, w i * q i y z) * H x z := by
  have hmp := DetStructures.countingProbability_mixture hw (fun i => hp i x)
  have hmq := DetStructures.countingProbability_mixture hw (fun i => hq i y)
  have hext (i : ι) (a : α) (b : β) :
      (∑' z, ENNReal.ofReal (p i a z) * ENNReal.ofReal (H z b)) =
        ∑' z, ENNReal.ofReal (q i b z) * ENNReal.ofReal (H a z) := by
    rw [← ofReal_weighted_tsum (hp i a) (fun z => hH0 z b) (fun z => hH1 z b),
      ← ofReal_weighted_tsum (hq i b) (hH0 a) (hH1 a), hdual]
  apply (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg (fun z => mul_nonneg (hmp.1 z) (hH0 z y)))
    (tsum_nonneg (fun z => mul_nonneg (hmq.1 z) (hH0 x z)))).mp
  rw [ofReal_weighted_tsum hmp (fun z => hH0 z y) (fun z => hH1 z y),
    ofReal_weighted_tsum hmq (hH0 x) (hH1 x)]
  have hpe (z : α) : ENNReal.ofReal (∑' i, w i * p i x z) =
      ∑' i, ENNReal.ofReal (w i) * ENNReal.ofReal (p i x z) :=
    ofReal_weighted_tsum hw (fun i => (hp i x).1 z)
      (fun i => DetStructures.countingProbability_le_one (hp i x) z)
  have hqe (z : β) : ENNReal.ofReal (∑' i, w i * q i y z) =
      ∑' i, ENNReal.ofReal (w i) * ENNReal.ofReal (q i y z) :=
    ofReal_weighted_tsum hw (fun i => (hq i y).1 z)
      (fun i => DetStructures.countingProbability_le_one (hq i y) z)
  simp_rw [hpe, hqe]
  exact Extended.mixture_duality _ _ _ _ hext x y

                                                                           
                                                                           
theorem poissonEvolution_eq_mixture {α : Type*} (c : ℝ) (p : α → α → ℝ)
    (t : ℝ) (x y : α) :
    DetStructures.poissonEvolution c p t x y =
      ∑' n : ℕ, (Real.exp (-(c * t)) * ((c * t) ^ n / (n.factorial : ℝ))) *
        DetStructures.matrixPower p n x y := by
  rw [DetStructures.poissonEvolution, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [neg_mul]
  ring

/-- A checked one-step duality propagates to the actual common-clock
Poissonized stochastic kernels. For a positive clock and nonnegative time,
the premise `0 ≤ c*t` follows by `mul_nonneg hc.le ht`. -/
theorem poissonEvolution_duality {α β : Type*}
    {p : α → α → ℝ} {q : β → β → ℝ} {H : α → β → ℝ}
    (hp : ∀ x, DetStructures.CountingProbability (p x))
    (hq : ∀ y, DetStructures.CountingProbability (q y))
    (hH0 : ∀ x y, 0 ≤ H x y) (hH1 : ∀ x y, H x y ≤ 1)
    (hstep : ∀ x y, (∑' z, p x z * H z y) = ∑' z, q y z * H x z)
    (c t : ℝ) (hct : 0 ≤ c * t) (x : α) (y : β) :
    (∑' z, DetStructures.poissonEvolution c p t x z * H z y) =
      ∑' z, DetStructures.poissonEvolution c q t y z * H x z := by
  simp_rw [poissonEvolution_eq_mixture]
  exact mixture_duality (DetStructures.poissonWeights_countingProbability (c * t) hct)
    (fun n => DetStructures.matrixPower_countingProbability hp n)
    (fun n => DetStructures.matrixPower_countingProbability hq n)
    hH0 hH1 (matrixPower_duality hp hq hH0 hH1 hstep) x y

end KM.DiscreteDuality
