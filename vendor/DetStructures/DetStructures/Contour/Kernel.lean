module

public import DetStructures.Contour.Poles
public import DetStructures.SpectralAlgebra

                                                                     
                                                                       
                                                                              
                                                                    
                                  
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric
open scoped BigOperators

namespace DetStructures.Contour

noncomputable def rho (rate : ℕ → ℝ) (x : ℕ) (w : ℂ) : ℂ :=
  ∏ k ∈ Finset.range x, (1 - w / (rate k : ℂ))


theorem rho_add (rate : ℕ → ℝ) (x n : ℕ) (w : ℂ) :
    rho rate (x + n) w = rho rate x w * rho (fun k => rate (x + k)) n w :=
  Finset.prod_range_add _ x n

theorem rho_differentiable (rate : ℕ → ℝ) (x : ℕ) :
    Differentiable ℂ (rho rate x) := by
  unfold rho
  exact Differentiable.fun_finsetProd fun k _ =>
    (differentiable_const (1 : ℂ)).sub (differentiable_id.div_const _)

theorem rho_ne_zero (rate : ℕ → ℝ) (x : ℕ) (w : ℂ)
    (hr : ∀ k, rate k ≠ 0) (hw : ∀ k, w ≠ (rate k : ℂ)) : rho rate x w ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  have hk : (rate k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr k)
  exact sub_ne_zero.mpr (Ne.symm (fun h => hw k ((div_eq_one_iff_eq hk).mp h)))



/-- A positively oriented circle containing every spatial pole strictly inside. -/
structure RateCircle (rate : ℕ → ℝ) where
  center : ℂ
  radius : ℝ
  radius_pos : 0 < radius
  rate_inside : ∀ k, (rate k : ℂ) ∈ ball center radius

theorem RateCircle.ne_rate {rate : ℕ → ℝ} (C : RateCircle rate)
    {w : ℂ} (hw : w ∈ sphere C.center C.radius) (k : ℕ) : w ≠ (rate k : ℂ) :=
  ne_of_mem_of_not_mem hw
    (Set.disjoint_left.mp sphere_disjoint_ball · (C.rate_inside k))

theorem RateCircle.rho_ne_zero {rate : ℕ → ℝ} (C : RateCircle rate)
    (hr : ∀ k, rate k ≠ 0) (x : ℕ) {w : ℂ} (hw : w ∈ sphere C.center C.radius) :
    rho rate x w ≠ 0 := DetStructures.Contour.rho_ne_zero rate x w hr (C.ne_rate hw)

noncomputable def kernel (rate : ℕ → ℝ) (C : RateCircle rate)
    (f : ℂ → ℂ) (x y : ℕ) : ℂ :=
  -(rate y : ℂ)⁻¹ * (2 * Real.pi * I)⁻¹ *
    ∮ w in C(C.center, C.radius), rho rate x w / rho rate (y + 1) w * f w

/-- The exact normalization and placement of factors in (14)--(15). -/
theorem kernel_paper (rate : ℕ → ℝ) (C : RateCircle rate)
    (f : ℂ → ℂ) (x y : ℕ) :
    kernel rate C f x y = -1 / ((rate y : ℂ) * 2 * Real.pi * I) *
      ∮ w in C(C.center, C.radius), rho rate x w * (f w / rho rate (y + 1) w) := by
  unfold kernel
  have heq : (fun w => rho rate x w / rho rate (y + 1) w * f w) =
      fun w => rho rate x w * (f w / rho rate (y + 1) w) := by
    funext w
    ring
  rw [heq]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem integrand_circleIntegrable (rate : ℕ → ℝ) (C : RateCircle rate)
    (hr : ∀ k, rate k ≠ 0) (f : ℂ → ℂ) (x y : ℕ)
    (hf : ContinuousOn f (sphere C.center C.radius)) :
    CircleIntegrable (fun w => rho rate x w / rho rate (y + 1) w * f w)
      C.center C.radius :=
  (((rho_differentiable rate x).continuous.continuousOn.div
    (rho_differentiable rate (y + 1)).continuous.continuousOn
    (fun _ hw => C.rho_ne_zero hr _ hw)).mul hf).circleIntegrable C.radius_pos.le

theorem rho_ratio_of_le (rate : ℕ → ℝ) (C : RateCircle rate)
    (hr : ∀ k, rate k ≠ 0) (x y : ℕ) (hxy : x ≤ y) {w : ℂ}
    (hw : w ∈ sphere C.center C.radius) :
    rho rate x w / rho rate y w = (rho (fun k => rate (x + k)) (y - x) w)⁻¹ := by
  have heq : y = x + (y - x) := by omega
  conv_lhs => rw [heq, rho_add]
  exact div_mul_cancel_left₀ (C.rho_ne_zero hr x hw) _

theorem rho_ratio_of_ge (rate : ℕ → ℝ) (C : RateCircle rate)
    (hr : ∀ k, rate k ≠ 0) (x y : ℕ) (hyx : y ≤ x) {w : ℂ}
    (hw : w ∈ sphere C.center C.radius) :
    rho rate x w / rho rate y w = rho (fun k => rate (y + k)) (x - y) w := by
  have heq : x = y + (x - y) := by omega
  conv_lhs => rw [heq, rho_add]
  exact mul_div_cancel_left₀ _ (C.rho_ne_zero hr y hw)

/-- Upper triangularity follows from holomorphy, not from a definition of the contour kernel. -/
theorem kernel_eq_zero_of_lt (rate : ℕ → ℝ) (C : RateCircle rate)
    (hr : ∀ k, rate k ≠ 0) (f : ℂ → ℂ) (x y : ℕ) (hyx : y < x)
    (hf : DifferentiableOn ℂ f (closedBall C.center C.radius)) :
    kernel rate C f x y = 0 := by
  have heq : (∮ w in C(C.center, C.radius), rho rate x w / rho rate (y + 1) w * f w) =
      ∮ w in C(C.center, C.radius), rho (fun k => rate (y + 1 + k)) (x - (y + 1)) w * f w := by
    apply circleIntegral.integral_congr C.radius_pos.le
    intro w hw
    dsimp only
    rw [rho_ratio_of_ge rate C hr x (y + 1) (by omega) hw]
  unfold kernel
  rw [heq]
  have hd := ((rho_differentiable (fun k => rate (y + 1 + k)) (x - (y + 1))).differentiableOn.mul hf)
  have hz : (∮ w in C(C.center, C.radius),
      rho (fun k => rate (y + 1 + k)) (x - (y + 1)) w * f w) = 0 :=
    (hd.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero C.radius_pos.le
  rw [hz, mul_zero]

theorem shifted_rho_inv (rate : ℕ → ℝ) (hr : ∀ k, rate k ≠ 0)
    (x n : ℕ) (w : ℂ) :
    (rho (fun k => rate (x + k)) n w)⁻¹ =
      (∏ k : Fin n, -(rate (x + k) : ℂ)) *
        poleProduct (List.ofFn (fun k : Fin n => (rate (x + k) : ℂ))) w := by
  simp only [rho, ← Fin.prod_univ_eq_prod_range, ← Finset.prod_inv_distrib,
    poleProduct, List.map_ofFn, List.prod_ofFn, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  have hk : (rate (x + k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr _)
  change (1 - w / (rate (x + k) : ℂ))⁻¹ = -(rate (x + k) : ℂ) * (w - (rate (x + k) : ℂ))⁻¹
  by_cases hw : w = (rate (x + k) : ℂ)
  · simp [hw, hk]
  · have hd : w - (rate (x + k) : ℂ) ≠ 0 := sub_ne_zero.mpr hw
    have he : 1 - w / (rate (x + k) : ℂ) ≠ 0 := by
      intro h
      exact hw ((div_eq_one_iff_eq hk).mp (sub_eq_zero.mp h).symm)
    field_simp
    ring

/-- The identity numerator gives the identity kernel, including coincident rates. -/
theorem kernel_one (rate : ℕ → ℝ) (C : RateCircle rate)
    (hr : ∀ k, rate k ≠ 0) (x y : ℕ) :
    kernel rate C (fun _ => 1) x y = if x = y then 1 else 0 := by
  classical
  by_cases hxy : x ≤ y
  · let n := y + 1 - x
    have hratio : (∮ w in C(C.center, C.radius), rho rate x w / rho rate (y + 1) w * 1) =
        (∏ k : Fin n, -(rate (x + k) : ℂ)) *
          ∮ w in C(C.center, C.radius),
            poleProduct (List.ofFn (fun k : Fin n => (rate (x + k) : ℂ))) w := by
      rw [← circleIntegral.integral_const_mul]
      apply circleIntegral.integral_congr C.radius_pos.le
      intro w hw
      dsimp only
      rw [mul_one, rho_ratio_of_le rate C hr x (y + 1) (by omega) hw, shifted_rho_inv rate hr]
    unfold kernel
    rw [hratio, integral_poleProduct _ _ _ C.radius_pos.le]
    · simp only [List.length_ofFn]
      by_cases heq : x = y
      · subst y
        have hn : n = 1 := by dsimp [n]; omega
        simp only [ite_true]
        change -(rate x : ℂ)⁻¹ * (2 * Real.pi * I)⁻¹ *
          ((∏ k : Fin n, -(rate (x + k) : ℂ)) *
            (if n = 1 then 2 * Real.pi * I else 0)) = 1
        rw [hn]
        simp only [Fin.prod_univ_one, Fin.val_zero, Nat.add_zero, ite_true]
        have hy : (rate x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr x)
        have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
          exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
        field_simp
      · have hn : n ≠ 1 := by dsimp [n]; omega
        simp [hn, heq]
    · intro a ha
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
      exact C.rate_inside _
  · rw [kernel_eq_zero_of_lt rate C hr _ x y (by omega) (differentiableOn_const 1)]
    simp only [ite_eq_right (show x ≠ y by omega)]

end DetStructures.Contour
