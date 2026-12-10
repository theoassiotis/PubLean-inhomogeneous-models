module

public import InhomogeneousModels.BlockToeplitzRHPMatrix
public import Mathlib.Analysis.Polynomial.Basic

/-! Exact finite moment reduction for the Cauchy transforms at infinity. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set Filter Bornology MeasureTheory
open scoped Topology Interval
namespace InhomogeneousModels.BlockToeplitzRHP

theorem eventually_off_trace (C : Contour) : ∀ᶠ z in cobounded ℂ, z∉C.trace := by
  obtain ⟨B,hB⟩ := C.isCompact_trace.exists_bound_of_continuousOn continuousOn_id
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) (B+1)] with z hz hzt
  have hb : ‖z‖≤B := hB z hzt
  linarith

/-- A compact contour and continuous density give an actual (O(z^{-1}))
Cauchy transform, independently of any moment vanishing. -/
theorem cauchy_isBigO_inv (C : Contour) {F : ℂ → ℂ} (hF : ContinuousOn F C.trace) :
    cauchy C F =O[cobounded ℂ] (fun z : ℂ => z⁻¹) := by
  obtain ⟨S,hS,hSB⟩ := C.isCompact_trace.isBounded.exists_pos_norm_le
  obtain ⟨B,hB⟩ := C.isCompact_trace.exists_bound_of_continuousOn hF
  let L : ℝ := (∫ t in 0..1, ‖deriv C.curve t‖) / ‖twoPiI‖
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨L*(max B 0*2),?_⟩
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) (2*S)] with z hz
  have hzpos : 0<‖z‖ := by linarith
  have hint : ∀ s∈C.trace, ‖F s*(s-z)⁻¹‖ ≤ (max B 0*2)*‖z⁻¹‖ := by
    intro s hs
    have hdiff : ‖z‖/2≤‖s-z‖ := by
      have htri : ‖z‖≤‖s‖+‖s-z‖ := by
        calc
          ‖z‖ = ‖s-(s-z)‖ := by rw [sub_sub_cancel]
          _ ≤ _ := norm_sub_le _ _
      linarith [hSB s hs]
    have hinv : ‖(s-z)⁻¹‖ ≤ 2*‖z⁻¹‖ := by
      rw [norm_inv,norm_inv,← div_eq_mul_inv,← inv_div]
      exact inv_anti₀ (by positivity) hdiff
    rw [norm_mul,mul_assoc]
    exact mul_le_mul ((hB s hs).trans (le_max_left _ _)) hinv (norm_nonneg _) (le_max_right _ _)
  change ‖C.integral (fun s => F s*(s-z)⁻¹)‖ ≤ L*(max B 0*2)*‖z⁻¹‖
  rw [mul_assoc]
  exact (C.norm_integral_le hint : _ ≤ L*_)

/-- Multiplication by the spectral variable takes one moment out of the
Cauchy integral, with the sign imposed by its (s-z) denominator. -/
theorem mul_cauchy_eq (C : Contour) {F : ℂ → ℂ} (hF : ContinuousOn F C.trace)
    {z : ℂ} (hz : z∉C.trace) :
    z*cauchy C F z = cauchy C (fun s => s*F s) z-C.integral F := by
  unfold cauchy
  rw [← C.integral_const_mul,
    ← C.integral_sub (f := fun s => s*F s*(s-z)⁻¹)
      ((continuousOn_id.mul hF).mul (inverse_sub_continuousOn C hz)) hF]
  apply C.integral_congr
  intro s hs
  have hn : s-z≠0 := sub_ne_zero.mpr (fun he => hz (he ▸ hs))
  change z*(F s*(s-z)⁻¹)=s*F s*(s-z)⁻¹-F s
  field_simp
  ring

/-- After the first (N) vanishing moments, the normalized transform is
exactly the Cauchy transform of the (N)-th power times the density. -/
theorem pow_mul_cauchy_eq_of_moments_zero (C : Contour) (N : ℕ) {F : ℂ → ℂ}
    (hF : ContinuousOn F C.trace)
    (hm : ∀ k : Fin N,C.integral (fun s => s^k.val*F s)=0)
    {z : ℂ} (hz : z∉C.trace) :
    z^N*cauchy C F z=cauchy C (fun s => s^N*F s) z := by
  induction N generalizing F with
  | zero => simp
  | succ N ih =>
    have h0 : C.integral F=0 := by simpa using hm ⟨0,by omega⟩
    have hs : ∀ k : Fin N,C.integral (fun s => s^k.val*(s*F s))=0 := by
      intro k
      simpa only [Fin.val_succ,pow_succ,mul_assoc] using hm k.succ
    rw [pow_succ,mul_assoc,mul_cauchy_eq C hF hz,h0,sub_zero,
      ih (F := fun s => s*F s) (continuousOn_id.mul hF) hs]
    simp only [pow_succ,mul_assoc]

/-- The remaining moment contributes its negative to the normalized
Cauchy transform at infinity. -/
theorem pow_mul_cauchy_eq_of_last_moment (C : Contour) {N : ℕ} (hN : 0<N)
    {F : ℂ → ℂ} (hF : ContinuousOn F C.trace) (A : ℂ)
    (hm : ∀ k : Fin N,C.integral (fun s => s^k.val*F s)=if k.val=N-1 then A else 0)
    {z : ℂ} (hz : z∉C.trace) :
    z^N*cauchy C F z=cauchy C (fun s => s^N*F s) z-A := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hs : ∀ k : Fin n,C.integral (fun s => s^k.val*F s)=0 := by
    intro k
    simpa [Nat.ne_of_lt k.isLt] using hm k.castSucc
  have hn : C.integral (fun s => s^n*F s)=A := by
    simpa using hm (Fin.last n)
  rw [pow_succ',mul_assoc,pow_mul_cauchy_eq_of_moments_zero C n hF hs hz,
    mul_cauchy_eq C (F := fun s => s^n*F s) ((continuousOn_id.pow n).mul hF) hz,hn]
  congr 1
  apply congrArg (fun J => cauchy C J z)
  funext s
  rw [pow_succ',mul_assoc]

end InhomogeneousModels.BlockToeplitzRHP
