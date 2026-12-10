module

public import DetStructures.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

                                                                   
                                                                           
                                                                             
                                                                         
                                                                             
                                                                       
@[expose] public section
noncomputable section
open scoped BigOperators
namespace DetStructures

@[simp] theorem Environment.rate_pos (E : Environment) (x : ℕ) : 0 < E.rate x :=
  E.lower_pos.trans_le (E.lower_le x)

@[simp] theorem Environment.rate_ne_zero (E : Environment) (x : ℕ) : E.rate x ≠ 0 :=
  (E.rate_pos x).ne'

@[simp] theorem Environment.complex_rate_ne_zero (E : Environment) (x : ℕ) :
    (E.rate x : ℂ) ≠ 0 := by
  exact_mod_cast E.rate_ne_zero x

theorem Environment.upper_pos (E : Environment) : 0 < E.upper :=
  (E.rate_pos 0).trans_le (E.le_upper 0)

theorem Environment.lower_le_upper (E : Environment) : E.lower ≤ E.upper :=
  (E.lower_le 0).trans (E.le_upper 0)

@[simp] theorem p_zero (E : Environment) (w : ℂ) : p E 0 w = 1 := by
  simp [p]

@[simp] theorem p_succ (E : Environment) (x : ℕ) (w : ℂ) :
    p E (x + 1) w = p E x w * ((E.rate x : ℂ) - w) / (E.rate x : ℂ) := by
  rw [p, Finset.prod_range_succ]
  change p E x w * (((E.rate x : ℂ) - w) / (E.rate x : ℂ)) = _
  rw [mul_div_assoc]

@[simp] theorem p_at_zero (E : Environment) (x : ℕ) : p E x 0 = 1 := by
  simp [p]

@[simp] theorem psi_zero (E : Environment) (w : ℂ) :
    psi E 0 w = (E.rate 0 : ℂ) / ((E.rate 0 : ℂ) - w) := by
  simp [psi]

theorem psi_succ (E : Environment) (x : ℕ) (w : ℂ) :
    psi E (x + 1) w = psi E x w *
      (E.rate (x + 1) : ℂ) / ((E.rate (x + 1) : ℂ) - w) := by
  rw [psi, Finset.prod_range_succ]
  change psi E x w * ((E.rate (x + 1) : ℂ) /
    ((E.rate (x + 1) : ℂ) - w)) = _
  rw [mul_div_assoc]

/-- Remark 1.6 holds even at poles under Lean's total division convention. -/
theorem psi_eq_inv_p (E : Environment) (x : ℕ) (w : ℂ) :
    psi E x w = (p E (x + 1) w)⁻¹ := by
  simp only [psi, p, ← Finset.prod_inv_distrib, inv_div]

/-- The pure-birth generator eigenfunction identity used in Lemma 3.7's proof. -/
theorem p_generator (E : Environment) (x : ℕ) (u : ℂ) :
    (E.rate x : ℂ) * (p E (x + 1) u - p E x u) = -u * p E x u := by
  rw [p_succ]
  field_simp
  ring

/-- Repeated rates are allowed: a product vanishes at every included rate. -/
theorem p_at_rate (E : Environment) (x k : ℕ) (hk : k < x) :
    p E x (E.rate k : ℂ) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hk)
  simp

/-- No spatial-rate pole lies on an outer circle permitted by Theorem 1.7. -/
theorem rate_norm_lt_outer (E : Environment) {R r : ℝ} (hC : GoodContours E R r) (x : ℕ) :
    ‖(E.rate x : ℂ)‖ < R := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (E.rate_pos x)]
  exact (E.le_upper x).trans_lt hC.1

/-- Inner circles are strictly smaller than every spatial rate. -/
theorem inner_lt_rate_norm (E : Environment) {R r : ℝ} (hC : GoodContours E R r) (x : ℕ) :
    r < ‖(E.rate x : ℂ)‖ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (E.rate_pos x)]
  exact hC.2.2.trans_le (E.lower_le x)

theorem goodContours_nested (E : Environment) {R r : ℝ} (hC : GoodContours E R r) :
    0 < r ∧ r < R :=
  ⟨hC.2.1, hC.2.2.trans_le E.lower_le_upper |>.trans hC.1⟩

end DetStructures
