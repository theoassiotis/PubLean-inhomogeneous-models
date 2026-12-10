module

public import InhomogeneousModels.GraphDualityAnalytic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! Cancellation of the Vandermonde through coincident coordinates and
boundary points, by density and continuity. -/
@[expose] public section

open Set Filter
open scoped Topology BigOperators
noncomputable section

namespace InhomogeneousModels.GraphDuality

/-- An entire function which is nonzero somewhere is nonzero on a dense set. -/
theorem dense_nonzero_of_analytic {n : ℕ} {V : (Fin n → ℂ) → ℂ}
    (hV : AnalyticOnNhd ℂ V Set.univ) (hne : ∃ w, V w ≠ 0) :
    Dense {w : Fin n → ℂ | V w ≠ 0} := by
  apply dense_iff_inter_open.mpr
  intro U hU hU₀
  by_contra hnone
  have heq : ∀ w ∈ U, V w = 0 := by
    intro w hw
    by_contra hne
    exact hnone ⟨w,hw,hne⟩
  obtain ⟨w,hw⟩ := hU₀
  have hevent : V =ᶠ[𝓝 w] 0 := by
    filter_upwards [hU.mem_nhds hw] with z hz
    exact heq z hz
  have hall : V = 0 := hV.eq_of_eventuallyEq analyticOnNhd_const hevent
  obtain ⟨v,hv⟩ := hne
  exact hv (congrFun hall v)

/-- The evaluation Vandermonde is entire in the full tuple. -/
theorem analyticOnNhd_vandermonde (n : ℕ) :
    AnalyticOnNhd ℂ (fun w : Fin n → ℂ => (Matrix.vandermonde w).det) Set.univ := by
  simp only [Matrix.det_vandermonde]
  apply Finset.analyticOnNhd_fun_prod
  intro i _
  apply Finset.analyticOnNhd_fun_prod
  intro j _
  exact ((ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).analyticOnNhd Set.univ).sub
    ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticOnNhd Set.univ)

/-- Tuples with distinct coordinates form a dense set. -/
theorem dense_injective_complex (n : ℕ) :
    Dense {w : Fin n → ℂ | Function.Injective w} := by
  have hn : ∃ w : Fin n → ℂ, (Matrix.vandermonde w).det ≠ 0 := by
    refine ⟨fun i => (i.val : ℂ), Matrix.det_vandermonde_ne_zero_iff.mpr ?_⟩
    intro i j hij
    exact Fin.ext (Nat.cast_injective hij)
  simpa only [Matrix.det_vandermonde_ne_zero_iff] using
    dense_nonzero_of_analytic (analyticOnNhd_vandermonde n) hn

                                                                        
                                                             
theorem eqOn_closure_of_vandermonde_mul_eq {n : ℕ}
    {F G : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hF : ContinuousOn F (closure U)) (hG : ContinuousOn G (closure U))
    (heq : ∀ w ∈ U, (Matrix.vandermonde (fun i => -w i)).det * F w =
      (Matrix.vandermonde (fun i => -w i)).det * G w) :
    EqOn F G (closure U) := by
  let D := {w : Fin n → ℂ | Function.Injective w}
  have hd : Dense D := dense_injective_complex n
  have hstart : EqOn F G (U ∩ D) := by
    intro w hw
    have hinj : Function.Injective (fun i => -w i) := neg_injective.comp hw.2
    exact mul_left_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr hinj) (heq w hw.1)
  apply hstart.of_subset_closure hF hG (fun _ h => subset_closure h.1)
  apply closure_minimal _ isClosed_closure
  intro w hw
  apply mem_closure_iff.mpr
  intro N hN hwN
  obtain ⟨z,hz⟩ := hd.inter_open_nonempty (N ∩ U) (hN.inter hU) ⟨w,hwN,hw⟩
  exact ⟨z,hz.1.1,hz.1.2,hz.2⟩

/-- The closed polydisk form used for the generating function in (122). -/
theorem eqOn_closedPolydisk_of_vandermonde_mul_eq {n : ℕ}
    {F G : (Fin n → ℂ) → ℂ} (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hF : ContinuousOn F {w | ∀ i, w i ∈ Metric.closedBall c r})
    (hG : ContinuousOn G {w | ∀ i, w i ∈ Metric.closedBall c r})
    (heq : ∀ w : Fin n → ℂ, (∀ i, w i ∈ Metric.ball c r) →
      (Matrix.vandermonde (fun i => -w i)).det * F w =
        (Matrix.vandermonde (fun i => -w i)).det * G w) :
    ∀ w : Fin n → ℂ, (∀ i, w i ∈ Metric.closedBall c r) → F w = G w := by
  let U : Set (Fin n → ℂ) := Set.univ.pi (fun _ => Metric.ball c r)
  have hUc : closure U = {w : Fin n → ℂ | ∀ i, w i ∈ Metric.closedBall c r} := by
    change closure (Set.univ.pi (fun _ : Fin n => Metric.ball c r)) = _
    rw [closure_pi_set]
    simp only [closure_ball c hr.ne']
    ext w
    simp [Set.mem_pi]
  have ho : IsOpen U := isOpen_set_pi (Set.toFinite _) (fun _ _ => Metric.isOpen_ball)
  have h := eqOn_closure_of_vandermonde_mul_eq ho (hUc ▸ hF) (hUc ▸ hG)
    (fun w hw => heq w (by simpa [U] using hw))
  simpa only [hUc, Set.EqOn, Set.mem_ofPred_eq] using h

end InhomogeneousModels.GraphDuality
