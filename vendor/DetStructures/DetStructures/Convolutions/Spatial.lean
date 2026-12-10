module
public import DetStructures.Convolutions.Core

/-! Actual finite convolution powers and the outer-circle formula, Lemma 3.5.
A finite p-prefix telescoping identity replaces contour deformation. The only
remainder is a proper pole product whose complete circle integral vanishes. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric
open scoped BigOperators
namespace DetStructures.CV

theorem poleProduct_append (l m : List ℂ) (w : ℂ) :
    Contour.poleProduct (l ++ m) w = Contour.poleProduct l w * Contour.poleProduct m w := by
  simp only [Contour.poleProduct, List.map_append, List.prod_append]

/-- The proper remainder has zero total residue, including all repeated rates. -/
theorem psi_div_pow_zero (E : Environment) (R : ℝ) (hR : E.upper < R) (y k : ℕ) :
    contour R (fun w => psi E y w / w ^ (k + 1)) = 0 := by
  let rates := List.ofFn (fun j : Fin (y + 1) => (E.rate j : ℂ))
  let poles := rates ++ List.replicate (k + 1) (0 : ℂ)
  let c : ℂ := ∏ j : Fin (y + 1), -(E.rate j : ℂ)
  have hp (w : ℂ) : psi E y w = c * Contour.poleProduct rates w := by
    rw [psi_eq_inv_p, p_eq_contour_rho]
    simpa only [Nat.zero_add] using Contour.shifted_rho_inv E.rate E.rate_ne_zero 0 (y + 1) w
  have hrep (w : ℂ) : Contour.poleProduct (List.replicate (k + 1) (0 : ℂ)) w = (w ^ (k + 1))⁻¹ := by
    simp only [Contour.poleProduct, List.map_replicate, List.prod_replicate, sub_zero, inv_pow]
  have he : (fun w => psi E y w / w ^ (k + 1)) = fun w => c * Contour.poleProduct poles w := by
    funext w
    rw [hp, show Contour.poleProduct poles w = Contour.poleProduct rates w *
      Contour.poleProduct (List.replicate (k + 1) (0 : ℂ)) w from poleProduct_append _ _ _, hrep]
    ring
  have hinside : ∀ a ∈ poles, a ∈ ball (0 : ℂ) R := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact (BO.outerCircle E R hR).rate_inside j
    · have ha0 : a = 0 := List.eq_of_mem_replicate ha
      rw [ha0]
      exact mem_ball_self (E.upper_pos.trans hR)
  have hlen : poles.length ≠ 1 := by
    simp only [poles, rates, List.length_append, List.length_ofFn, List.length_replicate]
    omega
  unfold contour
  rw [he, circleIntegral.integral_const_mul,
    Contour.integral_poleProduct poles 0 R (E.upper_pos.trans hR).le hinside,
    ite_eq_right hlen, mul_zero, mul_zero]

theorem outer_integrable (E : Environment) (R : ℝ) (hR : E.upper < R) (y x k : ℕ) :
    CircleIntegrable (fun w => psi E y w * p E x w / w ^ k) 0 R := by
  have hc := ((BO.psi_continuousOn E (BO.outerCircle E R hR) y).mul
    (BO.p_continuous E x).continuousOn).div (continuous_id.pow k).continuousOn
    (fun w hw => pow_ne_zero k (BO.sphere_ne_zero (E.upper_pos.trans hR) hw))
  exact hc.circleIntegrable (E.upper_pos.trans hR).le

/-- Lemma 3.5, including the zero-step identity, for literal convolution powers. -/
theorem spatialConvolution_contour (E : Environment) (R : ℝ) (hR : E.upper < R) (k y x : ℕ) :
    (spatialConvolution E k y x : ℂ) = -(E.rate y : ℂ)⁻¹ *
      contour R (fun w => psi E y w * p E x w / w ^ k) := by
  induction k generalizing x with
  | zero =>
    have hb := BO.birth_contour_radius E 0 (by rfl) R hR x y
    by_cases hyx : y = x
    · subst x
      simpa [spatialConvolution, birth_zero, delta] using hb
    · simpa [spatialConvolution, birth_zero, delta, hyx, Ne.symm hyx] using hb
  | succ k ih =>
    let f (z : ℕ) (w : ℂ) := -(E.rate z : ℂ)⁻¹ * (psi E y w * p E z w / w ^ k)
    have hf (z : ℕ) : CircleIntegrable (f z) 0 R := by
      simpa only [smul_eq_mul] using (outer_integrable E R hR y z k).const_fun_smul (a := -(E.rate z : ℂ)⁻¹)
    have hsum : (spatialConvolution E (k + 1) y x : ℂ) =
        -(E.rate y : ℂ)⁻¹ * contour R (fun w => ∑ z ∈ Finset.range x, f z w) := by
      simp only [spatialConvolution, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv]
      rw [contour_sum R (Finset.range x) f (fun z _ => hf z), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [ih, contour_const_mul]
      ring
    have hpoint : Set.EqOn (fun w => ∑ z ∈ Finset.range x, f z w)
        (fun w => psi E y w * p E x w / w ^ (k + 1) - psi E y w / w ^ (k + 1)) (sphere (0 : ℂ) R) := by
      intro w hw
      have hn := BO.sphere_ne_zero (E.upper_pos.trans hR) hw
      change (∑ z ∈ Finset.range x, -(E.rate z : ℂ)⁻¹ * (psi E y w * p E z w / w ^ k)) = _
      calc
        _ = psi E y w * (∑ z ∈ Finset.range x, -(E.rate z : ℂ)⁻¹ * p E z w) / w ^ k := by
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro z _
          ring
        _ = _ := by
          rw [p_prefix_sum E x w hn]
          change psi E y w * ((p E x w - 1) / w) / w ^ k =
            psi E y w * p E x w / w ^ (k + 1) - psi E y w / w ^ (k + 1)
          rw [pow_succ]
          field_simp
    have hz : CircleIntegrable (fun w => psi E y w / w ^ (k + 1)) 0 R := by
      simpa only [p_zero, mul_one] using outer_integrable E R hR y 0 (k + 1)
    rw [hsum, contour_congr (E.upper_pos.trans hR).le hpoint,
      contour_sub R _ _ (outer_integrable E R hR y x (k + 1)) hz, psi_div_pow_zero E R hR y k, sub_zero]

end DetStructures.CV
