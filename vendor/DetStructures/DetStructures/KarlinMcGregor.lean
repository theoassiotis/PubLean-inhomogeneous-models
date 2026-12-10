module

public import DetStructures.KarlinMcGregor.Semigroup

/-! Definition 2.4, arXiv:1910.09500v3: the determinant is the actual
sequential independent birth kernel killed when strict order fails.
The independent killed clock construction and its exact determinant identity
are in `KM.killedKernel` and `KM.killed_eq_karlinMcGregor`.
-/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace DetStructures

theorem karlinMcGregor_nonneg (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x y : W n) : 0 ≤ karlinMcGregor E n t x.val y.val := by
  rw [← KM.killed_eq_karlinMcGregor]
  exact KM.killedKernel_nonneg E t ht x y

/-- The row is summable and has mass at most one; the missing mass is killed. -/
theorem karlinMcGregor_submarkov (E : Environment) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (x : W n) :
    Summable (fun y : W n => karlinMcGregor E n t x.val y.val) ∧
      (∑' y : W n, karlinMcGregor E n t x.val y.val) ≤ 1 := by
  simp_rw [← KM.killed_eq_karlinMcGregor]
  exact KM.killedKernel_submarkov E t ht x

@[simp] theorem karlinMcGregor_zero (E : Environment) (n : ℕ) (x y : W n) :
    karlinMcGregor E n 0 x.val y.val = delta x y := by
  rw [← KM.killed_eq_karlinMcGregor, KM.killedKernel_zero]

/-- The sub-Markov semigroup law on the full strict chamber, with its actual
intermediate-state series proved summable. -/
theorem karlinMcGregor_semigroup (E : Environment) (n : ℕ) (s t : ℝ) (x y : W n) :
    Summable (fun z : W n => karlinMcGregor E n s x.val z.val * karlinMcGregor E n t z.val y.val) ∧
      karlinMcGregor E n (s + t) x.val y.val =
        ∑' z : W n, karlinMcGregor E n s x.val z.val * karlinMcGregor E n t z.val y.val := by
  simp_rw [← KM.killed_eq_karlinMcGregor]
  exact KM.killedKernel_semigroup E s t x y

end DetStructures
