module

public import DetStructures.Uniformization

/-! First moment of the actual uniformization Poisson coefficients. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace KM.GeneralGibbs

/-- The uniformization Poisson count has its parameter as first moment. -/
theorem poisson_mean_hasSum (v : ℝ) (hv : 0 ≤ v) :
    HasSum (fun n : ℕ => (Real.exp (-v) * v^n / (n.factorial : ℝ)) * (n : ℝ)) v := by
  let f : ℕ → ℝ := fun n => (Real.exp (-v) * v^n / (n.factorial : ℝ)) * (n : ℝ)
  have hw : HasSum (fun n : ℕ => Real.exp (-v) * (v^n / (n.factorial : ℝ))) 1 :=
    (DetStructures.poissonWeights_countingProbability v hv).2.1.hasSum_iff.mpr
      (DetStructures.poissonWeights_countingProbability v hv).2.2
  have hshift (n : ℕ) : f (n+1) = v * (Real.exp (-v) * (v^n / (n.factorial : ℝ))) := by
    dsimp only [f]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hn : (n : ℝ)+1 ≠ 0 := by positivity
    field_simp [hn]
  have hs : HasSum (fun n : ℕ => f (n+1)) v := by
    simp_rw [hshift]
    simpa only [mul_one] using hw.mul_left v
  have h := (hasSum_nat_add_iff 1).mp hs
  simpa [f] using h

/-- Same moment with the exact coefficient parenthesization in the checked
`poissonWeights_countingProbability` and `poissonEvolution` APIs. -/
theorem poisson_weights_mean_hasSum (v : ℝ) (hv : 0 ≤ v) :
    HasSum (fun n : ℕ => (Real.exp (-v) * (v^n / (n.factorial : ℝ))) * (n : ℝ)) v := by
  simpa only [mul_div_assoc] using poisson_mean_hasSum v hv

theorem poisson_weights_mean_summable (v : ℝ) (hv : 0 ≤ v) :
    Summable (fun n : ℕ => (Real.exp (-v) * (v^n / (n.factorial : ℝ))) * (n : ℝ)) :=
  (poisson_weights_mean_hasSum v hv).summable

theorem poisson_weights_mean_tsum (v : ℝ) (hv : 0 ≤ v) :
    (∑' n : ℕ, (Real.exp (-v) * (v^n / (n.factorial : ℝ))) * (n : ℝ)) = v :=
  (poisson_weights_mean_hasSum v hv).tsum_eq

#print axioms poisson_mean_hasSum
#print axioms poisson_weights_mean_hasSum
end KM.GeneralGibbs
