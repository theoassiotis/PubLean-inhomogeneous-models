module
public import DetStructures.KarlinMcGregor.FiniteSemigroup

/-! Finite backward-equation uniqueness on nonnegative time. No semigroup,
positivity, boundedness or determinant identity is assumed of the candidate. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.Operator
namespace DetStructures.TwoDynamics

theorem eq_exp_of_backward_nonneg {S : Type} [Fintype S] [DecidableEq S]
    (F : ℝ → Matrix S S ℝ) (Q : Matrix S S ℝ)
    (hzero : F 0 = 1)
    (hd : ∀ t, 0 ≤ t → HasDerivAt F (Q * F t) t) :
    ∀ t, 0 ≤ t → F t = NormedSpace.exp (t • Q) := by
  let G : ℝ → Matrix S S ℝ := fun t => NormedSpace.exp (t • (-Q)) * F t
  have hg (t : ℝ) (ht : 0 ≤ t) : HasDerivAt G 0 t := by
    change HasDerivAt (fun s => NormedSpace.exp (s • (-Q)) * F s) 0 t
    convert! (hasDerivAt_exp_smul_const (-Q) t).mul (hd t ht) using 1
    simp [Matrix.mul_assoc]
  have hc (t : ℝ) (ht : 0 ≤ t) : G t = 1 := by
    have hcont : ContinuousOn G (Set.Icc 0 t) := fun x hx =>
      (hg x hx.1).continuousAt.continuousWithinAt
    have hconst := constant_of_has_deriv_right_zero hcont
      (fun x hx => (hg x hx.1).hasDerivWithinAt) t (show t ∈ Set.Icc 0 t from ⟨ht, le_rfl⟩)
    simpa [G, hzero] using hconst
  intro t ht
  have h := congrArg (fun A => NormedSpace.exp (t • Q) * A) (hc t ht)
  have he : NormedSpace.exp (t • Q) * NormedSpace.exp (t • (-Q)) = 1 := by
    rw [smul_neg, ← NormedSpace.exp_add_of_commute ((Commute.refl (t • Q)).neg_right)]
    simp
  simpa only [G, ← Matrix.mul_assoc, he, Matrix.one_mul, Matrix.mul_one] using h

end DetStructures.TwoDynamics
