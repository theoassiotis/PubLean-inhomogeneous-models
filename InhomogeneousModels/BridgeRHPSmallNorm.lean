module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! External Banach/Neumann input for Proposition13.16, step4, arXiv v2.
The estimates concern an actual bounded operator and its constructed inverse;
no Riemann-Hilbert convergence is an assumed input. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open scoped Topology
namespace InhomogeneousModels.BridgeRHP.SmallNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

abbrev Operator (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E

/-- The actual inverse of I-T, constructed by the convergent Neumann series. -/
def inverseOneSub (T : Operator E) (hT : ‖T‖ < 1) : Operator E :=
  ((Units.oneSub T hT)⁻¹ : (Operator E)ˣ)

theorem inverseOneSub_series (T : Operator E) (hT : ‖T‖ < 1) :
    inverseOneSub T hT = ∑' n : ℕ, T^n := rfl

theorem inverseOneSub_mul (T : Operator E) (hT : ‖T‖ < 1) :
    inverseOneSub T hT * (1-T) = 1 :=
  (Units.oneSub T hT).inv_val

theorem mul_inverseOneSub (T : Operator E) (hT : ‖T‖ < 1) :
    (1-T) * inverseOneSub T hT = 1 :=
  (Units.oneSub T hT).val_inv

theorem inverseOneSub_norm_le (T : Operator E) (hT : ‖T‖ < 1) :
    ‖inverseOneSub T hT‖  ≤  (1-‖T‖)⁻¹ := by
  rw [inverseOneSub_series]
  have h := tsum_geometric_le_of_norm_lt_one T hT
  have hId : ‖(1 : Operator E)‖  ≤  1 := ContinuousLinearMap.norm_id_le
  linarith

/-- Solve the inhomogeneous small-norm boundary equation u=b+T u. -/
def solution (T : Operator E) (hT : ‖T‖ < 1) (b : E) : E := inverseOneSub T hT b

theorem solution_equation (T : Operator E) (hT : ‖T‖ < 1) (b : E) :
    solution T hT b = b + T (solution T hT b) := by
  have h := congrArg (fun A : Operator E => A b) (mul_inverseOneSub T hT)
  change solution T hT b - T (solution T hT b) = b at h
  exact sub_eq_iff_eq_add.mp h

theorem solution_unique (T : Operator E) (hT : ‖T‖ < 1) (b u : E)
    (hu : u=b+T u) : u=solution T hT b := by
  have he : (1-T) u=b := by
    change u-T u=b
    exact sub_eq_iff_eq_add.mpr hu
  have h := congrArg (inverseOneSub T hT) he
  change (inverseOneSub T hT * (1-T)) u=solution T hT b at h
  rw [inverseOneSub_mul] at h
  exact h

theorem existsUnique_solution (T : Operator E) (hT : ‖T‖ < 1) (b : E) :
    ∃! u : E, u=b+T u :=
  ⟨solution T hT b,solution_equation T hT b,fun u hu => solution_unique T hT b u hu⟩

theorem solution_norm_le (T : Operator E) (hT : ‖T‖ < 1) (b : E) :
    ‖solution T hT b‖  ≤  (1-‖T‖)⁻¹*‖b‖ :=
  ((inverseOneSub T hT).le_opNorm b).trans
    (mul_le_mul_of_nonneg_right (inverseOneSub_norm_le T hT) (norm_nonneg b))

/-- Quantitative convergence to the unperturbed solution, without assuming it. -/
theorem solution_sub_norm_le (T : Operator E) (hT : ‖T‖ < 1) (b : E) :
    ‖solution T hT b-b‖  ≤  ‖T‖*(1-‖T‖)⁻¹*‖b‖ := by
  have he : solution T hT b-b=T (solution T hT b) :=
    sub_eq_iff_eq_add.mpr ((solution_equation T hT b).trans (add_comm _ _))
  rw [he]
  exact (T.le_opNorm _).trans (by
    calc
      _  ≤  ‖T‖*((1-‖T‖)⁻¹*‖b‖) := mul_le_mul_of_nonneg_left (solution_norm_le T hT b) (norm_nonneg T)
      _ = _ := (mul_assoc _ _ _).symm)

/-- A uniform half-norm margin gives the useful source error constant two. -/
theorem solution_sub_norm_le_twice (T : Operator E) (hT : ‖T‖ ≤ 1/2) (b : E) :
    ‖solution T (by linarith) b-b‖  ≤  2*‖T‖*‖b‖ := by
  have hinv : (1-‖T‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1-‖T‖)).2
    linarith
  exact (solution_sub_norm_le T (by linarith) b).trans (by
    calc
      _ ≤ ‖T‖*2*‖b‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv (norm_nonneg T)) (norm_nonneg b)
      _ = _ := by ring)

end InhomogeneousModels.BridgeRHP.SmallNorm
