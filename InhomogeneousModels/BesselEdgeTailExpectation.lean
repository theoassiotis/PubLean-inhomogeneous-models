module

public import InhomogeneousModels.EdgeAutonomyContinuous

/-! A bounded drift estimate for the literal Poisson mixture. The
auxiliary discrete clock may grow with depth. Its rate cancels after
taking the first moment of the Poisson count. -/

@[expose] public section
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace InhomogeneousModels
namespace BesselEdgeTail

private def bernoulliTest {S : Type*} (f : S → ℝ) (x : S) (b : Bool) : ℝ :=
  if b then f x else 1 - f x

private theorem bernoulliTest_probability {S : Type*} {f : S → ℝ}
    (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1) (x : S) :
    DetStructures.CountingProbability (bernoulliTest f x) := by
  refine ⟨?_, (hasSum_fintype (bernoulliTest f x)).summable, ?_⟩
  · intro b
    cases b with
    | false => exact sub_nonneg.mpr (h₁ x)
    | true => exact h₀ x
  · rw [tsum_fintype]
    simp [bernoulliTest]

/-- A bounded nonnegative test has a summable expectation under a
normalized nonnegative counting law. -/
theorem bounded_expectation_summable {S : Type*} {p f : S → ℝ}
    (hp : DetStructures.CountingProbability p) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1) :
    Summable (fun x => p x * f x) :=
  hp.2.1.of_nonneg_of_le (fun x => mul_nonneg (hp.1 x) (h₀ x))
    (fun x => mul_le_of_le_one_right (hp.1 x) (h₁ x))

private theorem bounded_expectation_bounds {S : Type*} {p f : S → ℝ}
    (hp : DetStructures.CountingProbability p) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1) :
    0 ≤ (∑' y, p y * f y) ∧ (∑' y, p y * f y) ≤ 1 := by
  refine ⟨tsum_nonneg (fun y => mul_nonneg (hp.1 y) (h₀ y)), ?_⟩
  rw [← hp.2.2]
  exact Summable.tsum_le_tsum (fun y => mul_le_of_le_one_right (hp.1 y) (h₁ y))
    (bounded_expectation_summable hp h₀ h₁) hp.2.1

/-- A one-attempt upper drift bounds the accumulated drift of the
finite discrete clock, with the same test function at all steps. -/
private theorem matrixPower_expectation_le {S : Type*} {p : S → S → ℝ} {f : S → ℝ}
    (hp : ∀ x, DetStructures.CountingProbability (p x))
    (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1)
    (d : ℝ) (hstep : ∀ x, (∑' y, p x y * f y) ≤ f x + d) (k : ℕ) (x : S) :
    (∑' y, DetStructures.matrixPower p k x y * f y) ≤ f x + (k : ℝ) * d := by
  induction k generalizing x with
  | zero =>
    change (∑' y, DetStructures.delta x y * f y) ≤ _
    rw [tsum_eq_single x]
    · simp [DetStructures.delta]
    · intro y hy
      simp [DetStructures.delta, Ne.symm hy]
  | succ k ih =>
    have h := DetStructures.counting_matrix_assoc hp
      (DetStructures.matrixPower_countingProbability hp k)
      (bernoulliTest_probability h₀ h₁) x true
    change (∑' y, DetStructures.matrixPower p (k + 1) x y * f y) =
      ∑' q, p x q * (∑' y, DetStructures.matrixPower p k q y * f y) at h
    rw [h]
    have hprob := hp x
    have hs := bounded_expectation_summable hprob h₀ h₁
    have hs' := hprob.2.1.mul_right ((k : ℝ) * d)
    have hadd : Summable (fun q => p x q * (f q + (k : ℝ) * d)) := by
      simpa only [mul_add] using hs.add hs'
    have hb (q : S) := bounded_expectation_bounds
      (DetStructures.matrixPower_countingProbability hp k q) h₀ h₁
    have hleft := bounded_expectation_summable hprob (fun q => (hb q).1) (fun q => (hb q).2)

    calc
      _ ≤ ∑' q, p x q * (f q + (k : ℝ) * d) :=
        Summable.tsum_le_tsum (fun q => mul_le_mul_of_nonneg_left (ih q) (hprob.1 q)) hleft hadd
      _ = (∑' q, p x q * f q) + (k : ℝ) * d := by
        simp only [mul_add]
        rw [hs.tsum_add hs', tsum_mul_right, hprob.2.2, one_mul]
      _ ≤ f x + (↑(k + 1) : ℝ) * d := by
        push_cast
        linarith [hstep x]

def poissonCoefficient (v : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-v) * (v ^ n / (n.factorial : ℝ))

private theorem poissonCoefficient_probability {v : ℝ} (hv : 0 ≤ v) :
    DetStructures.CountingProbability (poissonCoefficient v) :=
  DetStructures.poissonWeights_countingProbability v hv

/-- The first moment of the actual Poisson weights used in uniformization. -/
theorem poissonCoefficient_firstMoment (v : ℝ) (hv : 0 ≤ v) :
    HasSum (fun n : ℕ => poissonCoefficient v n * (n : ℝ)) v := by
  have hs : HasSum (fun n : ℕ => poissonCoefficient v n * v) v := by
    have h := (poissonCoefficient_probability hv).2
    have hone : HasSum (poissonCoefficient v) 1 := h.2 ▸ h.1.hasSum
    simpa only [one_mul] using hone.mul_right v
  have htail : HasSum (fun n : ℕ => poissonCoefficient v (n + 1) * ((n + 1 : ℕ) : ℝ)) v := by
    apply hs.congr_fun
    intro n
    simp only [poissonCoefficient, pow_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn, hf]
  have hfull := (hasSum_nat_add_iff (f := fun n : ℕ => poissonCoefficient v n * (n : ℝ)) 1).mp htail
  simpa only [Finset.sum_range_one, Nat.cast_zero, mul_zero, add_zero] using hfull

/-- A bounded observable with drift at most d per clock attempt has
Poisson-mixture drift at most (clock × time) × d. -/
theorem poissonEvolution_expectation_le {S : Type*} {p : S → S → ℝ} {f : S → ℝ}
    (hp : ∀ x, DetStructures.CountingProbability (p x))
    (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1)
    (d : ℝ) (hstep : ∀ x, (∑' y, p x y * f y) ≤ f x + d)
    (clock t : ℝ) (ht : 0 ≤ clock * t) (x : S) :
    (∑' y, DetStructures.poissonEvolution clock p t x y * f y) ≤
      f x + clock * t * d := by
  let w := poissonCoefficient (clock * t)
  have hw : DetStructures.CountingProbability w := poissonCoefficient_probability ht
  have hmix := DetStructures.counting_matrix_assoc
    (p := fun _ : Unit => w) (q := fun k => DetStructures.matrixPower p k x)
    (r := bernoulliTest f) (fun _ => hw)
    (fun k => DetStructures.matrixPower_countingProbability hp k x)
    (bernoulliTest_probability h₀ h₁) () true
  change (∑' y, (∑' k, w k * DetStructures.matrixPower p k x y) * f y) =
    ∑' k, w k * (∑' y, DetStructures.matrixPower p k x y * f y) at hmix
  simp_rw [DetStructures.poissonEvolution_eq_tsum_weights]
  change (∑' y, (∑' k, w k * DetStructures.matrixPower p k x y) * f y) ≤ _
  rw [hmix]
  have hb (k : ℕ) := bounded_expectation_bounds
    (DetStructures.matrixPower_countingProbability hp k x) h₀ h₁
  have hleft := bounded_expectation_summable hw (fun k => (hb k).1) (fun k => (hb k).2)
  have hconst := hw.2.1.mul_right (f x)
  have hmoment : HasSum (fun k : ℕ => w k * (k : ℝ) * d) (clock * t * d) :=
    (poissonCoefficient_firstMoment (clock * t) ht).mul_right d
  have hadd : Summable (fun k : ℕ => w k * (f x + (k : ℝ) * d)) := by
    simpa only [mul_add, ← mul_assoc] using hconst.add hmoment.summable
  calc
    _ ≤ ∑' k : ℕ, w k * (f x + (k : ℝ) * d) :=
      Summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left
        (matrixPower_expectation_le hp h₀ h₁ d hstep k x) (hw.1 k)) hleft hadd
    _ = _ := by
      simp only [mul_add, ← mul_assoc]
      rw [hconst.tsum_add hmoment.summable, tsum_mul_right, hw.2.2, one_mul, hmoment.tsum_eq]

end BesselEdgeTail
end InhomogeneousModels
