module

public import KM.DiscreteDuality
public import DetStructures.Uniformization.Semigroup
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Generic clock thinning for countable stochastic uniformization. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped ENNReal NNReal BigOperators
namespace KM.UniformizationClock

/-- Extended-nonnegative counting kernels, with Tonelli convolution. -/
def Kernel (α : Type*) := α → α → ℝ≥0∞

namespace Kernel
variable {α : Type*}

instance : AddCommMonoid (Kernel α) :=
  inferInstanceAs (AddCommMonoid (α → α → ℝ≥0∞))
instance : Mul (Kernel α) := ⟨DiscreteDuality.Extended.comp⟩
instance : One (Kernel α) := ⟨fun x y => if x = y then 1 else 0⟩

instance : Semiring (Kernel α) where
  add_assoc p q r := by funext x y; exact add_assoc (p x y) (q x y) (r x y)
  zero_add p := by funext x y; exact zero_add (p x y)
  add_zero p := by funext x y; exact add_zero (p x y)
  add_comm p q := by funext x y; exact add_comm (p x y) (q x y)
  nsmul := nsmulRec
  mul_assoc p q r := DiscreteDuality.Extended.comp_assoc p q r
  one_mul p := by
    funext x y
    change (∑' z, (if x = z then 1 else 0) * p z y) = p x y
    simp
  mul_one p := by
    funext x y
    change (∑' z, p x z * (if z = y then 1 else 0)) = p x y
    simp
  zero_mul p := by
    funext x y
    change (∑' z, (0 : ℝ≥0∞) * p z y) = 0
    simp
  mul_zero p := by
    funext x y
    change (∑' z, p x z * (0 : ℝ≥0∞)) = 0
    simp
  left_distrib p q r := by
    funext x y
    change (∑' z, p x z * (q z y + r z y)) = _
    simp only [mul_add, ENNReal.tsum_add]
    rfl
  right_distrib p q r := by
    funext x y
    change (∑' z, (p x z + q x z) * r z y) = _
    simp only [add_mul, ENNReal.tsum_add]
    rfl
  natCast n := n • (1 : Kernel α)
  natCast_zero := by simp
  natCast_succ n := by simp [succ_nsmul]


@[simp] theorem add_apply (p q : Kernel α) (x y : α) : (p + q) x y = p x y + q x y := rfl
@[simp] theorem zero_apply (x y : α) : (0 : Kernel α) x y = 0 := rfl
@[simp] theorem one_apply (x y : α) : (1 : Kernel α) x y = if x = y then 1 else 0 := rfl

theorem mul_apply (p q : Kernel α) (x y : α) :
    (p * q) x y = ∑' z, p x z * q z y := rfl

theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Kernel α) (x y : α) :
    (∑ i ∈ s, f i) x y = ∑ i ∈ s, f i x y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

theorem nsmul_apply (n : ℕ) (p : Kernel α) (x y : α) :
    (n • p) x y = (n : ℝ≥0∞) * p x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, add_apply, ih]
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

def scale (a : ℝ≥0∞) (p : Kernel α) : Kernel α := fun x y => a * p x y

@[simp] theorem scale_one (p : Kernel α) : scale 1 p = p := by funext x y; simp [scale]

theorem scale_mul (a b : ℝ≥0∞) (p q : Kernel α) :
    scale a p * scale b q = scale (a * b) (p * q) := by
  funext x y
  change (∑' z, (a * p x z) * (b * q z y)) = (a * b) * ∑' z, p x z * q z y
  simp_rw [show ∀ z, (a * p x z) * (b * q z y) = (a * b) * (p x z * q z y) by
    intro z; ac_rfl]
  exact ENNReal.tsum_mul_left

theorem scale_pow (a : ℝ≥0∞) (p : Kernel α) (n : ℕ) :
    (scale a p) ^ n = scale (a ^ n) (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, scale_mul, ← pow_succ, ← pow_succ]

theorem scale_commute_unit (a b : ℝ≥0∞) (p : Kernel α) :
    Commute (scale a p) (scale b 1) := by
  show scale a p * scale b 1 = scale b 1 * scale a p
  rw [scale_mul, scale_mul, mul_one, one_mul, mul_comm a b]

theorem pow_eq_extended (p : Kernel α) (n : ℕ) :
    p ^ n = DiscreteDuality.Extended.power p n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', ih]; rfl

/-- Binomial powers in the genuine countable Tonelli convolution algebra. -/
theorem binomial_power (p : Kernel α) (a b : ℝ≥0∞) (n : ℕ) (x y : α) :
    (((scale a p + scale b (1 : Kernel α)) ^ n) : Kernel α) x y =
      ∑ ij ∈ Finset.antidiagonal n,
        (n.choose ij.1 : ℝ≥0∞) * a ^ ij.1 * b ^ ij.2 * (p ^ ij.1) x y := by
  rw [(scale_commute_unit a b p).add_pow']
  erw [sum_apply]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [nsmul_apply, scale_pow, scale_pow, one_pow, scale_mul, mul_one]
  dsimp only [scale]
  ac_rfl

end Kernel
/-- Nonnegative exponential-series coefficient, before Poisson normalization. -/
def coeff (v : ℝ≥0) (n : ℕ) : ℝ≥0∞ := ((v ^ n / (n.factorial : ℝ≥0) : ℝ≥0) : ℝ≥0∞)

theorem coeff_binomial (v a b : ℝ≥0) (n k j : ℕ) (hkj : k + j = n) :
    coeff v n * (n.choose k : ℝ≥0∞) * (a : ℝ≥0∞) ^ k * (b : ℝ≥0∞) ^ j =
      coeff (v * a) k * coeff (v * b) j := by
  have hfac : (n.choose k : ℝ≥0) * (k.factorial : ℝ≥0) * (j.factorial : ℝ≥0) =
      (n.factorial : ℝ≥0) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
    rw [show n - k = j by omega] at h
    exact_mod_cast h
  have hnum : (v ^ n / (n.factorial : ℝ≥0)) * (n.choose k : ℝ≥0) * a ^ k * b ^ j =
      ((v * a) ^ k / (k.factorial : ℝ≥0)) * ((v * b) ^ j / (j.factorial : ℝ≥0)) := by
    rw [← hfac, ← hkj, pow_add, mul_pow, mul_pow]
    have hk : (k.factorial : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj : (j.factorial : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hc : (n.choose k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
    have hc' : ((k + j).choose k : ℝ≥0) ≠ 0 := by rw [hkj]; exact hc
    field_simp [hk, hj, hc']
  dsimp only [coeff]
  exact_mod_cast hnum

theorem coeff_tsum (v : ℝ≥0) : ∑' n, coeff v n = ENNReal.ofReal (Real.exp (v : ℝ)) := by
  have hs := NormedSpace.expSeries_div_hasSum_exp (v : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at hs
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable]
  apply tsum_congr
  intro n
  simp only [coeff]
  change ((v ^ n / (n.factorial : ℝ≥0) : ℝ≥0) : ℝ≥0∞) =
    ENNReal.ofReal ((v ^ n / (n.factorial : ℝ≥0) : ℝ≥0) : ℝ)
  exact ENNReal.ofReal_coe_nnreal.symm

theorem tsum_antidiagonal (f : ℕ × ℕ → ℝ≥0∞) :
    (∑' n : ℕ, ∑ ij ∈ Finset.antidiagonal n, f ij) = ∑' k : ℕ, ∑' j : ℕ, f (k, j) := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  calc
    _ = ∑' n : ℕ, ∑' ij : ↥(Finset.antidiagonal n), f ij := by
      apply tsum_congr
      intro n
      rw [tsum_fintype]
      exact (Finset.sum_attach (Finset.antidiagonal n) f).symm
    _ = ∑' s : Σ n : ℕ, ↥(Finset.antidiagonal n), f s.2 :=
      (ENNReal.tsum_sigma _).symm
    _ = ∑' ij : ℕ × ℕ, f ij := e.tsum_eq f
    _ = _ := by simpa only [Prod.mk.eta] using (ENNReal.tsum_prod (f := fun k j => f (k, j)))

def expSeries {α : Type*} (v : ℝ≥0) (p : Kernel α) (x y : α) : ℝ≥0∞ :=
  ∑' n : ℕ, coeff v n * (p ^ n : Kernel α) x y

/-- Exponential series of a countable kernel plus scalar identity.
All rearrangements use Tonelli in ENNReal; no finite support is required. -/
theorem expSeries_affine {α : Type*} (v a b : ℝ≥0) (p : Kernel α) (x y : α) :
    expSeries v (Kernel.scale a p + Kernel.scale b 1) x y =
      expSeries (v * a) p x y * ENNReal.ofReal (Real.exp (v * b : ℝ≥0)) := by
  simp only [expSeries, Kernel.binomial_power]
  simp_rw [Finset.mul_sum]
  trans ∑' n : ℕ, ∑ ij ∈ Finset.antidiagonal n,
    coeff (v * a) ij.1 * coeff (v * b) ij.2 * (p ^ ij.1 : Kernel α) x y
  · apply tsum_congr
    intro n
    apply Finset.sum_congr rfl
    intro ij hij
    calc
      _ = (coeff v n * (n.choose ij.1 : ℝ≥0∞) * (a : ℝ≥0∞) ^ ij.1 *
          (b : ℝ≥0∞) ^ ij.2) * (p ^ ij.1 : Kernel α) x y := by ac_rfl
      _ = _ := by rw [coeff_binomial v a b n ij.1 ij.2 (Finset.mem_antidiagonal.mp hij)]
  rw [tsum_antidiagonal]
  have hinner (k : ℕ) :
      (∑' j : ℕ, coeff (v * a) k * coeff (v * b) j * (p ^ k : Kernel α) x y) =
        (coeff (v * a) k * (p ^ k : Kernel α) x y) *
          ENNReal.ofReal (Real.exp (v * b : ℝ≥0)) := by
    calc
      _ = ∑' j : ℕ, (coeff (v * a) k * (p ^ k : Kernel α) x y) * coeff (v * b) j := by
        apply tsum_congr
        intro j
        ac_rfl
      _ = _ := by rw [ENNReal.tsum_mul_left, coeff_tsum]
  simp_rw [hinner]
  exact ENNReal.tsum_mul_right

theorem coeff_eq_ofReal (v : ℝ≥0) (n : ℕ) :
    coeff v n = ENNReal.ofReal ((v : ℝ) ^ n / (n.factorial : ℝ)) := by
  change ((v ^ n / (n.factorial : ℝ≥0) : ℝ≥0) : ℝ≥0∞) =
    ENNReal.ofReal ((v ^ n / (n.factorial : ℝ≥0) : ℝ≥0) : ℝ)
  exact ENNReal.ofReal_coe_nnreal.symm

def ofRealKernel {α : Type*} (p : α → α → ℝ) : Kernel α := fun x y => ENNReal.ofReal (p x y)

theorem ofReal_matrixPower_eq_pow {α : Type*} {p : α → α → ℝ}
    (hp : ∀ x, DetStructures.CountingProbability (p x)) (n : ℕ) (x y : α) :
    ENNReal.ofReal (DetStructures.matrixPower p n x y) =
      (ofRealKernel p ^ n : Kernel α) x y := by
  rw [Kernel.pow_eq_extended]
  exact DiscreteDuality.ofReal_matrixPower hp n x y

/-- Bridge from the checked real Poisson series to the Tonelli algebra. -/
theorem ofReal_poissonEvolution {α : Type*} {p : α → α → ℝ}
    (hp : ∀ x, DetStructures.CountingProbability (p x)) (c t : ℝ)
    (hct : 0 ≤ c * t) (x y : α) :
    ENNReal.ofReal (DetStructures.poissonEvolution c p t x y) =
      ENNReal.ofReal (Real.exp (-(c * t))) *
        expSeries ⟨c * t, hct⟩ (ofRealKernel p) x y := by
  rw [DetStructures.poissonEvolution_eq_tsum_weights,
    DiscreteDuality.ofReal_weighted_tsum
      (DetStructures.poissonWeights_countingProbability (c * t) hct)
      (fun n => (DetStructures.matrixPower_countingProbability hp n x).1 y)
      (fun n => DetStructures.countingProbability_le_one
        (DetStructures.matrixPower_countingProbability hp n x) y)]
  simp_rw [ofReal_matrixPower_eq_pow hp,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [show ENNReal.ofReal (Real.exp (-(c * t))) *
      expSeries ⟨c * t, hct⟩ (ofRealKernel p) x y =
      ∑' n, ENNReal.ofReal (Real.exp (-(c * t))) *
        (coeff ⟨c * t, hct⟩ n * (ofRealKernel p ^ n : Kernel α) x y) by
      exact ENNReal.tsum_mul_left.symm]
  apply tsum_congr
  intro n
  rw [coeff_eq_ofReal]
  exact mul_assoc _ _ _

/-- Add dummy holds to a stochastic matrix at a larger clock. -/
def lazify {α : Type*} (a : ℝ) (p : α → α → ℝ) (x y : α) : ℝ :=
  a * p x y + (1 - a) * DetStructures.delta x y

theorem lazify_countingProbability {α : Type*} {p : α → α → ℝ}
    (hp : ∀ x, DetStructures.CountingProbability (p x)) {a : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (x : α) :
    DetStructures.CountingProbability (lazify a p x) := by
  have hb : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have hs := ((hp x).2.1.hasSum.mul_left a).add
    ((DetStructures.delta_countingProbability x).2.1.hasSum.mul_left (1 - a))
  simp only [(hp x).2.2, (DetStructures.delta_countingProbability x).2.2,
    mul_one, add_sub_cancel] at hs
  exact ⟨fun y => add_nonneg (mul_nonneg ha ((hp x).1 y))
      (mul_nonneg hb (DetStructures.delta_nonneg x y)), hs.summable, hs.tsum_eq⟩

theorem ofRealKernel_lazify {α : Type*} {p : α → α → ℝ}
    (hp : ∀ x, DetStructures.CountingProbability (p x)) {a : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ofRealKernel (lazify a p) =
      Kernel.scale (ENNReal.ofReal a) (ofRealKernel p) +
      Kernel.scale (ENNReal.ofReal (1 - a)) (1 : Kernel α) := by
  funext x y
  change ENNReal.ofReal (a * p x y + (1 - a) * DetStructures.delta x y) = _
  rw [ENNReal.ofReal_add (mul_nonneg ha ((hp x).1 y))
    (mul_nonneg (sub_nonneg.mpr ha1) (DetStructures.delta_nonneg x y)),
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (sub_nonneg.mpr ha1)]
  change _ = ENNReal.ofReal a * ENNReal.ofReal (p x y) +
    ENNReal.ofReal (1 - a) * (if x = y then 1 else 0)
  by_cases hxy : x = y <;> simp [DetStructures.delta, hxy]

/-- Generic clock thinning: dummy updates do not alter the actual Poisson
kernel. Only stochastic rows and a nonnegative Poisson parameter are needed. -/
theorem poissonEvolution_lazify {α : Type*} {p : α → α → ℝ}
    (hp : ∀ x, DetStructures.CountingProbability (p x)) (a : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (C t : ℝ) (hCt : 0 ≤ C * t) (x y : α) :
    DetStructures.poissonEvolution C (lazify a p) t x y =
      DetStructures.poissonEvolution (C * a) p t x y := by
  have hCat : 0 ≤ (C * a) * t := by
    convert mul_nonneg hCt ha using 1
    ring
  have hq := lazify_countingProbability hp ha ha1
  apply (ENNReal.ofReal_eq_ofReal_iff
    ((DetStructures.poissonEvolution_countingProbability hq C t hCt x).1 y)
    ((DetStructures.poissonEvolution_countingProbability hp (C * a) t hCat x).1 y)).mp
  let A : ℝ≥0 := ⟨a, ha⟩
  let B : ℝ≥0 := ⟨1 - a, sub_nonneg.mpr ha1⟩
  let v : ℝ≥0 := ⟨C * t, hCt⟩
  have hAr : (A : ℝ) = a := rfl
  have hBr : (B : ℝ) = 1 - a := rfl
  have hvr : (v : ℝ) = C * t := rfl
  have hA : ENNReal.ofReal a = (A : ℝ≥0∞) := by
    rw [← hAr]; exact ENNReal.ofReal_coe_nnreal
  have hB : ENNReal.ofReal (1 - a) = (B : ℝ≥0∞) := by
    rw [← hBr]; exact ENNReal.ofReal_coe_nnreal
  have hva : v * A = (⟨(C * a) * t, hCat⟩ : ℝ≥0) := by
    apply Subtype.ext
    change (v : ℝ) * (A : ℝ) = (C * a) * t
    rw [hvr, hAr]
    ring
  rw [ofReal_poissonEvolution hq C t hCt,
    ofRealKernel_lazify hp ha ha1, hA, hB, expSeries_affine,
    ofReal_poissonEvolution hp (C * a) t hCat, ← hva]
  have hexp : ENNReal.ofReal (Real.exp (-(C * t))) *
      ENNReal.ofReal (Real.exp (v * B : ℝ≥0)) =
      ENNReal.ofReal (Real.exp (-((C * a) * t))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    change -(C * t) + (v : ℝ) * (B : ℝ) = -((C * a) * t)
    rw [hvr, hBr]
    ring
  calc
    _ = (ENNReal.ofReal (Real.exp (-(C * t))) *
        ENNReal.ofReal (Real.exp (v * B : ℝ≥0))) *
          expSeries (v * A) (ofRealKernel p) x y := by ac_rfl
    _ = _ := by rw [hexp]

/-- Increasing a positive auxiliary clock from c to C inserts dummy holds
with probability 1-c/C and leaves every nonnegative-time transition unchanged. -/
theorem clock_thinning {α : Type*} {p : α → α → ℝ}
    (hp : ∀ x, DetStructures.CountingProbability (p x)) (c C : ℝ)
    (hc : 0 < c) (hcC : c ≤ C) (t : ℝ) (ht : 0 ≤ t) (x y : α) :
    DetStructures.poissonEvolution C (lazify (c / C) p) t x y =
      DetStructures.poissonEvolution c p t x y := by
  have hC : 0 < C := hc.trans_le hcC
  have h := poissonEvolution_lazify hp (c / C) (div_nonneg hc.le hC.le)
    ((div_le_one hC).mpr hcC) C t (mul_nonneg hC.le ht) x y
  rw [mul_div_cancel₀ c hC.ne'] at h
  exact h

/-- Coordinate scheduling at one of N+1 equally likely updates. -/
theorem natural_clock_thinning {α : Type*} {p : α → α → ℝ}
    (hp : ∀ x, DetStructures.CountingProbability (p x)) (c : ℝ) (hc : 0 ≤ c)
    (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : α) :
    DetStructures.poissonEvolution (((N : ℝ) + 1) * c)
      (lazify (1 / ((N : ℝ) + 1)) p) t x y =
        DetStructures.poissonEvolution c p t x y := by
  have hn : 0 < (N : ℝ) + 1 := by positivity
  have hn1 : (1 : ℝ) ≤ (N : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have h := poissonEvolution_lazify hp (1 / ((N : ℝ) + 1)) (by positivity)
    ((div_le_one hn).mpr hn1) (((N : ℝ) + 1) * c) t
    (mul_nonneg (mul_nonneg hn.le hc) ht) x y
  have he : (((N : ℝ) + 1) * c) * (1 / ((N : ℝ) + 1)) = c := by
    field_simp
  rw [he] at h
  exact h

#print axioms Kernel.binomial_power
#print axioms expSeries_affine
#print axioms poissonEvolution_lazify
#print axioms clock_thinning
#print axioms natural_clock_thinning

end KM.UniformizationClock
