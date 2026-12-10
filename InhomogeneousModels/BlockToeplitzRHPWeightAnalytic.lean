module

public import InhomogeneousModels.BlockToeplitzRHPWeight

/-! Piecewise holomorphicity and the literal one-sided limits of the source
Cauchy blocks for a circular rate contour. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Topology
namespace InhomogeneousModels.BlockToeplitzRHP

/-- The circular rate contour supplies the closed disk of holomorphicity. -/
theorem circleRateContour_closedBall_subset {a : Rates} {R : ℝ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hC : RateContour a R (circleContour c r hr)) :
    closedBall c r ⊆ halfPlane R := by
  have h := hC.1
  rw [circleContour_trace,circleContour_inside,sphere_union_ball] at h
  exact h

theorem weightCauchy_eq_inside {a : Rates} {R : ℝ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hC : RateContour a R (circleContour c r hr))
    {d : ℕ} {ι : Type*} {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (H : Matrix ι (Fin d) (Polynomial ℂ)) {z : ℂ} (hz : z∈ball c r) :
    weightCauchy a (circleContour c r hr) f N M m H z = weightInside a f N M m H z := by
  ext i j
  rw [weightCauchy_eq a (circleContour c r hr)]
  exact cauchy_meromorphic_circle_inside hr (convex_halfPlane R) (isOpen_halfPlane R)
    (circleRateContour_closedBall_subset hr hC) (rateNodes a 0 (M+N))
    (by simpa only [circleContour_inside] using rateNodes_inside hC 0 (M+N))
    (numerator_differentiableOn a N M m hf H i j) hz

theorem weightCauchy_eq_outside {a : Rates} {R : ℝ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hC : RateContour a R (circleContour c r hr))
    {d : ℕ} {ι : Type*} {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (H : Matrix ι (Fin d) (Polynomial ℂ)) {z : ℂ} (hz : z∈(closedBall c r)ᶜ) :
    weightCauchy a (circleContour c r hr) f N M m H z = weightOutside a f N M m H z := by
  ext i j
  rw [weightCauchy_eq a (circleContour c r hr)]
  exact cauchy_meromorphic_circle_outside hr (isOpen_halfPlane R)
    (circleRateContour_closedBall_subset hr hC) (rateNodes a 0 (M+N))
    (by simpa only [circleContour_inside] using rateNodes_inside hC 0 (M+N))
    (numerator_differentiableOn a N M m hf H i j) hz

theorem weightInside_differentiableOn {a : Rates} {R : ℝ} {C : Contour}
    (hC : RateContour a R C) {d : ℕ} {ι : Type*}
    {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (H : Matrix ι (Fin d) (Polynomial ℂ)) (i : ι) (j : Fin d) :
    DifferentiableOn ℂ (fun z => weightInside a f N M m H z i j) (halfPlane R) :=
  quotient_differentiableOn (isOpen_halfPlane R) _ (fun b hb =>
    hC.1 (Or.inr (rateNodes_inside hC 0 (M+N) b hb)))
    (numerator_differentiableOn a N M m hf H i j)

theorem weightOutside_differentiableOn {a : Rates} {d : ℕ} {ι : Type*}
    (f : ℕ → BlockToeplitz.Symbol d) (N M m : ℕ)
    (H : Matrix ι (Fin d) (Polynomial ℂ)) (i : ι) (j : Fin d)
    {U : Set ℂ} (hU : ∀ z∈U,∀ b∈rateNodes a 0 (M+N),z≠b) :
    DifferentiableOn ℂ (fun z => weightOutside a f N M m H z i j) U :=
  (principalPart_differentiableOn _ _ hU).neg

theorem weightCauchy_differentiableOn {a : Rates} {R : ℝ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hC : RateContour a R (circleContour c r hr))
    {d : ℕ} {ι : Type*} {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (H : Matrix ι (Fin d) (Polynomial ℂ)) (i : ι) (j : Fin d) :
    DifferentiableOn ℂ (fun z => weightCauchy a (circleContour c r hr) f N M m H z i j)
      (sphere c r)ᶜ := by
  have he : (sphere c r)ᶜ = ball c r ∪ (closedBall c r)ᶜ := by
    ext z
    simp only [mem_compl_iff,mem_sphere,mem_union,mem_ball,mem_closedBall,not_le]
    exact ne_iff_lt_or_gt
  rw [he]
  apply DifferentiableOn.union_of_isOpen _ _ isOpen_ball isClosed_closedBall.isOpen_compl
  · exact ((weightInside_differentiableOn hC N M m hf H i j).mono
      (ball_subset_closedBall.trans (circleRateContour_closedBall_subset hr hC))).congr
      (fun z hz => congrArg (fun A => A i j) (weightCauchy_eq_inside hr hC N M m hf H hz))
  · apply (weightOutside_differentiableOn f N M m H i j (fun z hz b hb hzB => ?_)).congr
      (fun z hz => congrArg (fun A => A i j) (weightCauchy_eq_outside hr hC N M m hf H hz))
    have hn := rateNodes_inside hC 0 (M+N) b hb
    rw [circleContour_inside] at hn
    exact hz (hzB.symm ▸ ball_subset_closedBall hn)

theorem weightCauchy_boundary_inside {a : Rates} {R : ℝ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hC : RateContour a R (circleContour c r hr))
    {d : ℕ} {ι : Type*} {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (H : Matrix ι (Fin d) (Polynomial ℂ)) (i : ι) (j : Fin d) {z : ℂ}
    (hz : z∈sphere c r) :
    Tendsto (fun s => weightCauchy a (circleContour c r hr) f N M m H s i j)
      (𝓝[ball c r] z) (𝓝 (weightInside a f N M m H z i j)) := by
  simp_rw [weightCauchy_eq a (circleContour c r hr)]
  exact cauchy_meromorphic_boundary_inside hr (convex_halfPlane R) (isOpen_halfPlane R)
    (circleRateContour_closedBall_subset hr hC) (rateNodes a 0 (M+N))
    (by simpa only [circleContour_inside] using rateNodes_inside hC 0 (M+N))
    (numerator_differentiableOn a N M m hf H i j) hz

theorem weightCauchy_boundary_outside {a : Rates} {R : ℝ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hC : RateContour a R (circleContour c r hr))
    {d : ℕ} {ι : Type*} {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (H : Matrix ι (Fin d) (Polynomial ℂ)) (i : ι) (j : Fin d) {z : ℂ}
    (hz : z∈sphere c r) :
    Tendsto (fun s => weightCauchy a (circleContour c r hr) f N M m H s i j)
      (𝓝[(closedBall c r)ᶜ] z) (𝓝 (weightOutside a f N M m H z i j)) := by
  simp_rw [weightCauchy_eq a (circleContour c r hr)]
  exact cauchy_meromorphic_boundary_outside hr (isOpen_halfPlane R)
    (circleRateContour_closedBall_subset hr hC) (rateNodes a 0 (M+N))
    (by simpa only [circleContour_inside] using rateNodes_inside hC 0 (M+N))
    (numerator_differentiableOn a N M m hf H i j) hz

end InhomogeneousModels.BlockToeplitzRHP
