module

public import InhomogeneousModels.BridgeRHPTransformAlgebra
public import InhomogeneousModels.BridgeRHPCauchyInverse
public import Mathlib.Topology.Instances.Matrix

/-! Quantitative cancellation of the normalized scalar Riemann–Hilbert
errors on separated inner and outer traces. -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Topology BigOperators Matrix.Norms.Operator
open Filter Set

namespace InhomogeneousModels.BridgeRHP

/-- The mixed matrix entry left after the exact rate-product cancellation. -/
def relativeEntry (Jout Jin : ℂ → ScalarMatrix) (wz : ℂ × ℂ) : ℂ :=
  ((Jout wz.1)⁻¹ * Jin wz.2) 1 1

private theorem near_one_isUnit {A : ScalarMatrix} (hA : ‖A-1‖ ≤ 1/2) : IsUnit A := by
  let D : ScalarMatrix := 1-A
  have hd : ‖D‖≤1/2 := by simpa only [D, norm_sub_rev] using hA
  let U := Units.oneSub D (hd.trans_lt (by norm_num))
  have hU : (↑U : ScalarMatrix) = A := by simp [U, Units.val_oneSub, D]
  exact hU ▸ U.isUnit

/-- Separate fixed-trace bounds give a mixed two-variable entry estimate. -/
theorem eventually_relativeEntry_sub_one_le {U V : Set ℂ} {Jout Jin : ℕ → ℂ → ScalarMatrix}
    {q BOut BIn : ℝ} (hq0 : 0≤q) (hq1 : q<1)
    (hout : ∀ᶠ N in atTop, ∀ w∈U, ‖Jout N w-1‖≤BOut*q^N)
    (hin : ∀ᶠ N in atTop, ∀ z∈V, ‖Jin N z-1‖≤BIn*q^N) :
    ∀ᶠ N in atTop, ∀ wz∈U×ˢV,
      ‖relativeEntry (Jout N) (Jin N) wz-1‖≤(2*(BOut+BIn))*q^N := by
  have ht : Tendsto (fun N : ℕ => BOut*q^N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul BOut
  have hsmall : ∀ᶠ N in atTop, BOut*q^N<1/2 :=
    (tendsto_order.1 ht).2 _ (by norm_num)
  filter_upwards [hout, hin, hsmall] with n ho hi hs wz hwz
  have hA := ho wz.1 hwz.1
  have hB := hi wz.2 hwz.2
  calc
    _ ≤ 2*(‖Jout n wz.1-1‖+‖Jin n wz.2-1‖) :=
      by
        simpa only [relativeEntry, Matrix.one_apply_eq] using
          Cauchy.matrix_inverse_mul_entry_sub_one_norm_le (Jout n wz.1) (Jin n wz.2)
            (hA.trans hs.le) (1 : Fin 2) (1 : Fin 2)
    _ ≤ 2*(BOut*q^n+BIn*q^n) := mul_le_mul_of_nonneg_left (add_le_add hA hB) (by norm_num)
    _ = _ := by ring

/-- The mixed normalized entry converges uniformly to one. -/
theorem relativeEntry_tendstoUniformlyOn {U V : Set ℂ} {Jout Jin : ℕ → ℂ → ScalarMatrix}
    {q BOut BIn : ℝ} (hq0 : 0≤q) (hq1 : q<1)
    (hout : ∀ᶠ N in atTop, ∀ w∈U, ‖Jout N w-1‖≤BOut*q^N)
    (hin : ∀ᶠ N in atTop, ∀ z∈V, ‖Jin N z-1‖≤BIn*q^N) :
    TendstoUniformlyOn (fun N => relativeEntry (Jout N) (Jin N)) (fun _ => 1) atTop (U×ˢV) := by
  have ht : Tendsto (fun N : ℕ => (2*(BOut+BIn))*q^N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (2*(BOut+BIn))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [eventually_relativeEntry_sub_one_le hq0 hq1 hout hin,
    (tendsto_order.1 ht).2 _ hε] with n hn hsmall wz hwz
  rw [dist_comm, dist_eq_norm]
  exact (hn wz hwz).trans_lt hsmall

private theorem continuousOn_matrixInv {U : Set ℂ} {Jout : ℂ → ScalarMatrix}
    (hc : ContinuousOn Jout U) (hdet : ∀ w∈U, (Jout w).det≠0) :
    ContinuousOn (fun w => (Jout w)⁻¹) U := by
  intro w hw
  have h : ContinuousAt Ring.inverse (Jout w).det := by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hdet w hw)
  exact (continuousAt_matrix_inv _ h).comp_continuousWithinAt (hc w hw)

/-- Continuous traces produce a continuous mixed density for all sufficiently
large indices, since the outer errors lie in the unit neighbourhood. -/
theorem relativeEntry_continuous_eventually {U V : Set ℂ} {Jout Jin : ℕ → ℂ → ScalarMatrix}
    {q BOut : ℝ} (hq0 : 0≤q) (hq1 : q<1)
    (hout : ∀ᶠ N in atTop, ∀ w∈U, ‖Jout N w-1‖≤BOut*q^N)
    (hcOut : ∀ᶠ N in atTop, ContinuousOn (Jout N) U)
    (hcIn : ∀ᶠ N in atTop, ContinuousOn (Jin N) V) :
    ∀ᶠ N in atTop, ContinuousOn (relativeEntry (Jout N) (Jin N)) (U×ˢV) := by
  have ht : Tendsto (fun N : ℕ => BOut*q^N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul BOut
  have hsmall : ∀ᶠ N in atTop, BOut*q^N<1/2 :=
    (tendsto_order.1 ht).2 _ (by norm_num)
  filter_upwards [hout, hcOut, hcIn, hsmall] with n ho hco hci hs
  have hdet (w : ℂ) (hw : w∈U) : (Jout n w).det≠0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (Jout n w)).mp (near_one_isUnit ((ho w hw).trans hs.le)))
  have hco' : ContinuousOn (fun wz : ℂ × ℂ => (Jout n wz.1)⁻¹) (U×ˢV) :=
    (continuousOn_matrixInv hco hdet).comp continuous_fst.continuousOn (fun _ hwz => hwz.1)
  have hci' : ContinuousOn (fun wz : ℂ × ℂ => Jin n wz.2) (U×ˢV) :=
    hci.comp continuous_snd.continuousOn (fun _ hwz => hwz.2)
  exact ((continuous_apply (1 : Fin 2)).comp (continuous_apply (1 : Fin 2))).comp_continuousOn
    (hco'.mul hci')

end InhomogeneousModels.BridgeRHP
