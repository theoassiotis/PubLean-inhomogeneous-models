module

public import InhomogeneousModels.BridgeRHPTransformInfinity
public import InhomogeneousModels.BridgeRHPCauchyTriangular
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! The scalar error function of Proposition 13.16 on the three
regions cut out by the two auxiliary circles. The middle expression uses
one analytic continuation through the cancelled unit-circle jump. -/
@[expose] public section

noncomputable section
open Set Filter Bornology Metric
open scoped Topology Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.BridgeRHP
open BridgeScalar

/-- The literal scalar factorization data on an annulus and its two sides. -/
structure Factorization (F Sp Sm : ℂ → ℂ) (η : ℝ) (M : ℕ) : Prop where
  product : ∀ z, F z = Sp z * Sm z
  plus_holomorphic : ∀ z, ‖z‖ < η⁻¹ → DifferentiableAt ℂ Sp z
  minus_holomorphic : ∀ z, η < ‖z‖ → DifferentiableAt ℂ Sm z
  plus_nonzero : ∀ z, ‖z‖ < η⁻¹ → Sp z ≠ 0
  minus_nonzero : ∀ z, η < ‖z‖ → Sm z ≠ 0
  minus_normalized : Tendsto (fun z => Sm z / z^M) (cobounded ℂ) (𝓝 1)

/-- Data of the shifted finite scalar Riemann–Hilbert matrix, with its
analytic continuations on the overlap. The jump uses the actual symbol. -/
structure ShiftedSolution (a : Rates) (c η : ℝ) (M N : ℕ) (F : ℂ → ℂ)
    (Yi Yo : ℂ → ScalarMatrix) : Prop where
  inside_holomorphic : ∀ z, ‖z‖ < η⁻¹ → DifferentiableAt ℂ Yi z
  outside_holomorphic : ∀ z, c < ‖z‖ → DifferentiableAt ℂ Yo z
  extension_jump : ∀ z, η < ‖z‖ → ‖z‖ < η⁻¹ →
    Yi z = Yo z * upper (F z / p a (M+N) (1-z))
  normalized : Tendsto (fun z => Yo z * infinityNormalization N z) (cobounded ℂ) (𝓝 1)

@[fun_prop] theorem differentiableAt_mat2 {a b c d : ℂ → ℂ} {z : ℂ}
    (ha : DifferentiableAt ℂ a z) (hb : DifferentiableAt ℂ b z)
    (hc : DifferentiableAt ℂ c z) (hd : DifferentiableAt ℂ d z) :
    DifferentiableAt ℂ (fun z => mat2 (a z) (b z) (c z) (d z)) z := by
  apply differentiableAt_pi.mpr
  intro i
  apply differentiableAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

/-- The three formulas for the small-norm problem. -/
def errorInside (A : ℂ) (Sp : ℂ → ℂ) (Yi : ℂ → ScalarMatrix) (z : ℂ) : ScalarMatrix :=
  Yi z * (modelInner A (Sp z))⁻¹

def errorMiddle (A : ℂ) (Q F Sp : ℂ → ℂ) (Yi : ℂ → ScalarMatrix) (z : ℂ) : ScalarMatrix :=
  Yi z * innerLens (Q z) (F z) * (modelInner A (Sp z))⁻¹

def errorOutside (A : ℂ) (Q Sm : ℂ → ℂ) (Yo : ℂ → ScalarMatrix) (z : ℂ) : ScalarMatrix :=
  Yo z * (modelOuter A (Q z) (Sm z))⁻¹

/-- Same inner model on both sides of the first auxiliary circle. -/
theorem errorInside_jump {A Q F Sp : ℂ} (hA : A ≠ 0) (hSp : Sp ≠ 0) (Y : ScalarMatrix) :
    Y * (modelInner A Sp)⁻¹ =
      (Y * innerLens Q F * (modelInner A Sp)⁻¹) * upper (-(A*Sp)^2*(Q/F)) := by
  have hi := modelInner_mul_inv hA hSp
  have hj := (mul_eq_one_comm.mp hi : (modelInner A Sp)⁻¹ * modelInner A Sp = 1)
  rw [← conjugate_inner hA hSp Q F]
  simp only [mul_assoc, ← mul_assoc ((modelInner A Sp)⁻¹), hj, one_mul]
  rw [← mul_assoc (innerLens Q F), innerLens, lower_mul, neg_div, neg_add_cancel, lower_zero, one_mul]

/-- After cancellation of the unit-circle jump, the middle expression
also has its lensed exterior form. -/
theorem errorMiddle_eq_exterior {A P Q Sp Sm : ℂ}
    (hA : A ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0) (hSp : Sp ≠ 0) (hSm : Sm ≠ 0)
    (Yi Yo : ScalarMatrix) (hY : Yi = Yo * upper ((Sp*Sm)/Q)) :
    Yi * innerLens Q (Sp*Sm) * (modelInner A Sp)⁻¹ =
      Yo * normalize P Q * outerLens P Q (Sp*Sm) * (modelOuter A P Sm)⁻¹ := by
  rw [hY, ← normalize_mul_jump hP hQ]
  simp only [mul_assoc]
  rw [← mul_assoc (normalizedJump _ _ _), normalizedJump_mul_innerLens hP hQ (mul_ne_zero hSp hSm),
    mul_assoc (outerLens _ _ _), centralJump_mul_modelInner_inv hA hP hSp hSm]

/-- The outer jump after changing from the lensed exterior to the outer error. -/
theorem errorMiddle_jump {A P Q Sp Sm : ℂ}
    (hA : A ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0) (hSp : Sp ≠ 0) (hSm : Sm ≠ 0)
    (Yi Yo : ScalarMatrix) (hY : Yi = Yo * upper ((Sp*Sm)/Q)) :
    Yi * innerLens Q (Sp*Sm) * (modelInner A Sp)⁻¹ =
      (Yo * (modelOuter A Q Sm)⁻¹) *
        lower ((Sm/(A*P))^2*(P^2/(Q*(Sp*Sm)))) := by
  rw [errorMiddle_eq_exterior hA hP hQ hSp hSm Yi Yo hY,
    ← conjugate_outer hA hP hSm, ← normalize_mul_modelOuter_inv hA hP hQ hSm]
  have hi := modelOuter_mul_inv hA hP hSm
  have hj := (mul_eq_one_comm.mp hi : (modelOuter A P Sm)⁻¹ * modelOuter A P Sm = 1)
  simp only [mul_assoc, ← mul_assoc ((modelOuter A P Sm)⁻¹), hj, one_mul]

theorem errorInside_differentiable {A : ℂ} {Sp : ℂ → ℂ} {Yi : ℂ → ScalarMatrix} {z : ℂ}
    (hA : A ≠ 0) (hSp : ContinuousAt Sp z) (hS : Sp z ≠ 0)
    (hdSp : DifferentiableAt ℂ Sp z) (hY : DifferentiableAt ℂ Yi z) :
    DifferentiableAt ℂ (errorInside A Sp Yi) z := by
  have hn : ∀ᶠ w in 𝓝 z, Sp w ≠ 0 := hSp.eventually (isOpen_compl_singleton.mem_nhds hS)
  apply (hY.mul ((differentiableAt_mat2 (differentiableAt_const 0)
    (hdSp.const_mul A) ((hdSp.const_mul A).inv (mul_ne_zero hA hS)).neg
    (differentiableAt_const 0)).neg)).congr_of_eventuallyEq
  filter_upwards [hn] with w hw
  exact congrArg (Yi w * ·) (modelInner_inv hA hw)

theorem errorMiddle_differentiable {A : ℂ} {Q F Sp : ℂ → ℂ}
    {Yi : ℂ → ScalarMatrix} {z : ℂ}
    (hA : A ≠ 0) (hF : F z ≠ 0) (hS : Sp z ≠ 0)
    (hdQ : DifferentiableAt ℂ Q z) (hdF : DifferentiableAt ℂ F z)
    (hdSp : DifferentiableAt ℂ Sp z) (hY : DifferentiableAt ℂ Yi z) :
    DifferentiableAt ℂ (errorMiddle A Q F Sp Yi) z := by
  have hl : DifferentiableAt ℂ (fun z => innerLens (Q z) (F z)) z :=
    differentiableAt_mat2 (differentiableAt_const 1) (differentiableAt_const 0)
      (hdQ.neg.div hdF hF) (differentiableAt_const 1)
  exact errorInside_differentiable hA hdSp.continuousAt hS hdSp (hY.mul hl)

theorem errorOutside_differentiable {A : ℂ} {Q Sm : ℂ → ℂ}
    {Yo : ℂ → ScalarMatrix} {z : ℂ} (hA : A ≠ 0) (hQ : Q z ≠ 0) (hS : Sm z ≠ 0)
    (hdQ : DifferentiableAt ℂ Q z) (hdSm : DifferentiableAt ℂ Sm z)
    (hY : DifferentiableAt ℂ Yo z) : DifferentiableAt ℂ (errorOutside A Q Sm Yo) z := by
  have hqn : ∀ᶠ w in 𝓝 z, Q w ≠ 0 := hdQ.continuousAt.eventually
    (isOpen_compl_singleton.mem_nhds hQ)
  have hsn : ∀ᶠ w in 𝓝 z, Sm w ≠ 0 := hdSm.continuousAt.eventually
    (isOpen_compl_singleton.mem_nhds hS)
  apply (hY.mul (differentiableAt_mat2 (hdSm.div (hdQ.const_mul A) (mul_ne_zero hA hQ))
    (differentiableAt_const 0) (differentiableAt_const 0)
    ((hdQ.const_mul A).div hdSm hS))).congr_of_eventuallyEq
  filter_upwards [hqn, hsn] with w hwQ hwS
  exact congrArg (Yo w * ·) (modelOuter_inv hA hwQ hwS)

/-- Three actual analytic sections of the error function, normalized at infinity. -/
def sections {a : Rates} {c η r R : ℝ} {M N : ℕ} {F Sp Sm : ℂ → ℂ}
    {Yi Yo : ℂ → ScalarMatrix} (hc : 0 ≤ c) (hcη : c < η) (hηr : η < r)
    (hrR : r < R) (hRη : R < η⁻¹) (hFac : Factorization F Sp Sm η M)
    (hY : ShiftedSolution a c η M N F Yi Yo) (ha : CoreBounds a c) :
    Cauchy.Sections ScalarMatrix r R := by
  let A : ℂ := rateProduct a (M+N)
  let Q (z : ℂ) := p a (M+N) (1-z)
  have hA : A ≠ 0 := by
    change ((rateProduct a (M+N) : ℝ) : ℂ) ≠ 0
    exact_mod_cast (rateProduct_pos a (M+N)).ne'
  have hdQ (z : ℂ) : DifferentiableAt ℂ Q z := by
    have hsub : DifferentiableAt ℂ (fun w : ℂ => 1-w) z := by fun_prop
    exact (differentiable_p a (M+N)).differentiableAt.comp z hsub
  have hIn (z : ℂ) (hz : ‖z‖ ≤ r) : DifferentiableAt ℂ (errorInside A Sp Yi) z := by
    have hzη := hz.trans_lt (hrR.trans hRη)
    have hdS := hFac.plus_holomorphic z hzη
    exact errorInside_differentiable hA hdS.continuousAt (hFac.plus_nonzero z hzη)
      hdS (hY.inside_holomorphic z hzη)
  have hMid (z : ℂ) (hlo : r ≤ ‖z‖) (hhi : ‖z‖ ≤ R) :
      DifferentiableAt ℂ (errorMiddle A Q F Sp Yi) z := by
    have hloη := hηr.trans_le hlo
    have hhiη := hhi.trans_lt hRη
    have hFn : F z ≠ 0 := by
      rw [hFac.product]
      exact mul_ne_zero (hFac.plus_nonzero z hhiη) (hFac.minus_nonzero z hloη)
    have hdF : DifferentiableAt ℂ F z := by
      rw [show F = fun w => Sp w * Sm w from funext hFac.product]
      exact (hFac.plus_holomorphic z hhiη).mul (hFac.minus_holomorphic z hloη)
    exact errorMiddle_differentiable hA hFn (hFac.plus_nonzero z hhiη) (hdQ z) hdF
      (hFac.plus_holomorphic z hhiη) (hY.inside_holomorphic z hhiη)
  have hOut (z : ℂ) (hz : R ≤ ‖z‖) : DifferentiableAt ℂ (errorOutside A Q Sm Yo) z := by
    have hηz := hηr.trans (hrR.trans_le hz)
    have hcz := hcη.trans hηz
    exact errorOutside_differentiable hA (p_ne_zero hc ha _ _ hcz)
      (hFac.minus_nonzero z hηz) (hdQ z) (hFac.minus_holomorphic z hηz)
      (hY.outside_holomorphic z hcz)
  exact
    { inner := errorInside A Sp Yi
      middle := errorMiddle A Q F Sp Yi
      outer := errorOutside A Q Sm Yo
      atInfinity := 1
      continuous_inner := fun z hz => (hIn z (by simpa [mem_closedBall,dist_zero_right] using hz)).continuousAt.continuousWithinAt
      continuous_middle := fun z hz => (hMid z (by simpa [mem_ball,dist_zero_right] using hz.2)
        (by simpa [mem_closedBall,dist_zero_right] using hz.1)).continuousAt.continuousWithinAt
      continuous_outer := fun z hz => (hOut z (by simpa [mem_ball,dist_zero_right] using hz)).continuousAt.continuousWithinAt
      differentiable_inner := fun z hz => hIn z (by simpa [mem_ball,dist_zero_right] using (ball_subset_closedBall hz))
      differentiable_middle := fun z hz => hMid z
        (show r ≤ ‖z‖ from (show r < ‖z‖ by
          simpa only [mem_closedBall, dist_zero_right, not_le] using hz.2).le)
        (by simpa [mem_closedBall,dist_zero_right] using (ball_subset_closedBall hz.1))
      differentiable_outer := fun z hz => hOut z (show R ≤ ‖z‖ from
        (show R < ‖z‖ by simpa [mem_compl_iff,mem_closedBall,dist_zero_right] using hz).le)
      tendsto_outer := transformedExterior_tendsto a M N Sm Yo hFac.minus_normalized hY.normalized }

end InhomogeneousModels.BridgeRHP
