module

public import InhomogeneousModels.BlockToeplitzRHPDeterminant

/-! Existence and uniqueness for the actual circular matrix RHP of
Theorem 13.4. Uniqueness uses its literal one-sided limits and infinity
condition, with no extension through the contour as a premise. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Bornology
open scoped Topology BigOperators
namespace InhomogeneousModels.BlockToeplitzRHP

/-- The source conditions on a circle. Values on the contour itself are
represented by the actual inside and outside limits. -/
structure IsCircleRHPSolution {d : ℕ} (a : Rates) (f : ℕ → BlockToeplitz.Symbol d)
    (N M m : ℕ) (c : ℂ) (r : ℝ) (Y : ℂ → BlockMatrix d) : Prop where
  holomorphic : ∀ i j,DifferentiableOn ℂ (fun z => Y z i j) (sphere c r)ᶜ
  normalized : NormalizedAtInfinity N Y
  traces : ∃ Yplus Yminus : ℂ → BlockMatrix d,∀ z∈sphere c r,
    (∀ i j,Tendsto (fun s => Y s i j) (𝓝[ball c r] z) (𝓝 (Yplus z i j))) ∧
    (∀ i j,Tendsto (fun s => Y s i j) (𝓝[(closedBall c r)ᶜ] z) (𝓝 (Yminus z i j))) ∧
    Yplus z=Yminus z*jumpMatrix a f N M m z

/-- The displayed finite Cauchy-block matrix satisfies all source conditions. -/
theorem solutionMatrix_isRHPSolution {a : Rates} {R : ℝ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hC : RateContour a R (circleContour c r hr))
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hN : 0<N) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a (circleContour c r hr) f N M m).det≠0) :
    IsCircleRHPSolution a f N M m c r (solutionMatrix a (circleContour c r hr) f N M m) := by
  refine ⟨solutionMatrix_differentiableOn hr hC N M m hf,
    solutionMatrix_normalized hC N M m hN hf hG,?_⟩
  refine ⟨insideMatrix a (circleContour c r hr) f N M m,
    outsideMatrix a (circleContour c r hr) f N M m,?_⟩
  intro z hz
  exact ⟨fun i j => solutionMatrix_boundary_inside hr hC N M m hf i j hz,
    fun i j => solutionMatrix_boundary_outside hr hC N M m hf i j hz,
    matrix_boundary_jump hC f N M m (by simpa only [circleContour_trace] using hz)⟩

private theorem continuousOn_matrix_of_entries {α ι κ : Type*} [TopologicalSpace α]
    {F : α → Matrix ι κ ℂ} {U : Set α}
    (h : ∀ i j,ContinuousOn (fun z => F z i j) U) : ContinuousOn F U := by
  change ContinuousOn (fun z => (fun i j => F z i j)) U
  exact continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (h i))

private theorem differentiableOn_matrix_mul_entries {ι : Type*} [Fintype ι]
    {F G : ℂ → Matrix ι ι ℂ} {U : Set ℂ}
    (hF : ∀ i j,DifferentiableOn ℂ (fun z => F z i j) U)
    (hG : ∀ i j,DifferentiableOn ℂ (fun z => G z i j) U) (i j : ι) :
    DifferentiableOn ℂ (fun z => (F z*G z) i j) U := by
  simp only [Matrix.mul_apply]
  exact DifferentiableOn.fun_sum (fun k _ => (hF i k).mul (hG k j))

private theorem differentiableOn_adjugate_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℂ → Matrix ι ι ℂ} {U : Set ℂ}
    (hF : ∀ i j,DifferentiableOn ℂ (fun z => F z i j) U) (i j : ι) :
    DifferentiableOn ℂ (fun z => (F z).adjugate i j) U := by
  simp only [Matrix.adjugate_apply]
  apply differentiableOn_det_of_entries
  intro k l
  by_cases hk : k=j
  · subst k
    simpa only [Matrix.updateRow_self] using differentiableOn_const
      (c := ((Pi.single i (1 : ℂ)) : ι → ℂ) l)
  · simpa only [Matrix.updateRow_ne hk] using hF k l

private theorem adjugate_eq_inv_of_det_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.det=1) : A.adjugate=A⁻¹ := by
  rw [Matrix.inv_def,hA]
  simp

/-- On the domain off the contour, every solution satisfying the printed
conditions equals the actual Cauchy-block construction. -/
theorem solutionMatrix_unique {a : Rates} {R : ℝ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hC : RateContour a R (circleContour c r hr))
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hN : 0<N) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a (circleContour c r hr) f N M m).det≠0)
    {X : ℂ → BlockMatrix d} (hX : IsCircleRHPSolution a f N M m c r X) :
    EqOn X (solutionMatrix a (circleContour c r hr) f N M m) (sphere c r)ᶜ := by
  let C := circleContour c r hr
  let Y := solutionMatrix a C f N M m
  let Yin := insideMatrix a C f N M m
  let Yout := outsideMatrix a C f N M m
  let Xin : ℂ → BlockMatrix d := fun z =>
    Matrix.of (fun i j => extendFrom (ball c r) (fun s => X s i j) z)
  let Xout : ℂ → BlockMatrix d := fun z =>
    Matrix.of (fun i j => extendFrom (closedBall c r)ᶜ (fun s => X s i j) z)
  let Zin : ℂ → BlockMatrix d := fun z => Xin z*(Yin z).adjugate
  let Zout : ℂ → BlockMatrix d := fun z => Xout z*(Yout z).adjugate
  obtain ⟨Xplus,Xminus,hlimits⟩ := hX.traces
  have hXi : ∀ i j,DifferentiableOn ℂ (fun z => X z i j) (ball c r) := by
    intro i j
    exact (hX.holomorphic i j).mono (fun z hz hs => (mem_ball.mp hz).ne (mem_sphere.mp hs))
  have hXo : ∀ i j,DifferentiableOn ℂ (fun z => X z i j) (closedBall c r)ᶜ := by
    intro i j
    exact (hX.holomorphic i j).mono (fun z hz hs => hz (sphere_subset_closedBall hs))
  have hXi_eq : EqOn Xin X (ball c r) := by
    intro z hz
    ext i j
    exact extendFrom_extends (hXi i j).continuousOn z hz
  have hXo_eq : EqOn Xout X (closedBall c r)ᶜ := by
    intro z hz
    ext i j
    exact extendFrom_extends (hXo i j).continuousOn z hz
  have hXi_boundary : EqOn Xin Xplus (sphere c r) := by
    intro z hz
    ext i j
    apply extendFrom_eq _ ((hlimits z hz).1 i j)
    rw [closure_ball c hr.ne']
    exact sphere_subset_closedBall hz
  have hXo_boundary : EqOn Xout Xminus (sphere c r) := by
    intro z hz
    ext i j
    apply extendFrom_eq _ ((hlimits z hz).2.1 i j)
    rw [closure_exterior hr]
    exact fun hx => (mem_ball.mp hx).ne (mem_sphere.mp hz)
  have hcXi : ContinuousOn Xin (closedBall c r) :=
    continuousOn_matrix_of_entries (fun i j => continuousOn_extendFrom_ball hr (hXi i j)
      (fun z hz => (hlimits z hz).1 i j))
  have hcXo : ContinuousOn Xout (ball c r)ᶜ :=
    continuousOn_matrix_of_entries (fun i j => continuousOn_extendFrom_exterior hr (hXo i j)
      (fun z hz => (hlimits z hz).2.1 i j))
  have hdYi := fun i j => (insideMatrix_differentiableOn hC N M m hf i j).mono
    (circleRateContour_closedBall_subset hr hC)
  have hdYo := fun i j => outsideMatrix_differentiableOn a C f N M m
    (rateNodes_away_on_ball_compl hr hC N M) i j
  have hcAdj : Continuous (fun A : BlockMatrix d => A.adjugate) := continuous_id.matrix_adjugate
  have hcZi : ContinuousOn Zin (closedBall c r) :=
    hcXi.mul (hcAdj.comp_continuousOn' (continuousOn_matrix_of_entries (fun i j =>
      (hdYi i j).continuousOn)))
  have hcZo : ContinuousOn Zout (ball c r)ᶜ :=
    hcXo.mul (hcAdj.comp_continuousOn' (continuousOn_matrix_of_entries (fun i j =>
      (hdYo i j).continuousOn)))
  have hdZi : ∀ i j,DifferentiableOn ℂ (fun z => Zin z i j) (ball c r) :=
    differentiableOn_matrix_mul_entries
      (fun i j => (hXi i j).congr (fun z hz => congrArg (fun A => A i j) (hXi_eq hz)))
      (fun i j => differentiableOn_adjugate_entries
        (fun k l => (hdYi k l).mono ball_subset_closedBall) i j)
  have hdZo : ∀ i j,DifferentiableOn ℂ (fun z => Zout z i j) (closedBall c r)ᶜ :=
    differentiableOn_matrix_mul_entries
      (fun i j => (hXo i j).congr (fun z hz => congrArg (fun A => A i j) (hXo_eq hz)))
      (fun i j => differentiableOn_adjugate_entries
        (fun k l => (hdYo k l).mono (compl_subset_compl.mpr ball_subset_closedBall)) i j)
  obtain ⟨detIn,detOut⟩ := solutionMatrix_determinant_pieces hr hC N M m hN hf hG
  have hcY : EqOn Yin (fun z => Yout z*jumpMatrix a f N M m z) (sphere c r) := by
    intro z hz
    exact matrix_boundary_jump hC f N M m (by simpa only [circleContour_trace] using hz)
  have hZeq : EqOn Zin Zout (sphere c r) := by
    intro z hz
    have hzIn : z∈closedBall c r := sphere_subset_closedBall hz
    have hzOut : z∈(ball c r)ᶜ := fun h => (mem_ball.mp h).ne (mem_sphere.mp hz)
    have hUi : IsUnit (Yin z).det := by
      change IsUnit (insideMatrix a C f N M m z).det
      rw [detIn z hzIn]
      exact isUnit_one
    have hUo : IsUnit (Yout z).det := by
      change IsUnit (outsideMatrix a C f N M m z).det
      rw [detOut z hzOut]
      exact isUnit_one
    change Xin z*(Yin z).adjugate=Xout z*(Yout z).adjugate
    rw [hXi_boundary hz,hXo_boundary hz,adjugate_eq_inv_of_det_one (detIn z hzIn),
      adjugate_eq_inv_of_det_one (detOut z hzOut)]
    have hp : (Xminus z*(Yout z)⁻¹)*Yin z=Xplus z := by
      rw [hcY hz,← Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_right _ _ hUo,
        ← (hlimits z hz).2.2]
    rw [← hp,Matrix.mul_nonsing_inv_cancel_right _ _ hUi]
  have hYon := (solutionMatrix_normalized hC N M m hN hf hG).tendsto
  have hYnInv : Tendsto (fun z => (Y z*inverseNormalization d N z)⁻¹)
      (cobounded ℂ) (𝓝 1) := by
    have hc : ContinuousAt (Ring.inverse : ℂ → ℂ) (1 : BlockMatrix d).det := by
      rw [Matrix.det_one,Ring.inverse_eq_inv']
      exact continuousAt_inv₀ one_ne_zero
    simpa only [inv_one,Function.comp_def,Y,C] using ((continuousAt_matrix_inv (1 : BlockMatrix d) hc).tendsto.comp hYon)
  have hZInf : Tendsto Zout (cobounded ℂ) (𝓝 1) := by
    have h := hX.normalized.tendsto.mul hYnInv
    simp only [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_outside_closedBall c r,eventually_ne_zero_cobounded] with z hz hz0
    have hzOut := compl_subset_compl.mpr ball_subset_closedBall hz
    change X z*inverseNormalization d N z*(Y z*inverseNormalization d N z)⁻¹ =
      Xout z*(Yout z).adjugate
    have hUn : IsUnit (inverseNormalization d N z).det := by rw [det_inverseNormalization d N hz0]; exact isUnit_one
    have hy : Y z=Yout z := solutionMatrix_eq_outside hr hC N M m hf hz
    rw [hXo_eq hz,Matrix.mul_inv_rev,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_right _ _ hUn,hy,adjugate_eq_inv_of_det_one (detOut z hzOut)]
  have he (i j : BlockIndices d) := circle_eq_const_of_matching hr
    ((continuous_apply_apply i j).comp_continuousOn' hcZi)
    ((continuous_apply_apply i j).comp_continuousOn' hcZo) (hdZi i j) (hdZo i j)
    (fun _ hz => congrArg (fun A => A i j) (hZeq hz))
    ((continuous_apply_apply i j).continuousAt.tendsto.comp hZInf)
  intro z hz
  have hYunit : IsUnit (Y z).det := by
    rw [solutionMatrix_det_eq_one hr hC N M m hN hf hG hz]
    exact isUnit_one
  have hXY : X z*(Y z)⁻¹=1 := by
    rcases sphere_compl_parts hz with hi|ho
    · have hm : Zin z=1 := by ext i j; exact (he i j).1 (ball_subset_closedBall hi)
      have hy : Y z=Yin z := solutionMatrix_eq_inside hr hC N M m hf hi
      rw [hy,← hXi_eq hi,← adjugate_eq_inv_of_det_one (detIn z (ball_subset_closedBall hi))]
      exact hm
    · have hm : Zout z=1 := by ext i j; exact (he i j).2 (compl_subset_compl.mpr ball_subset_closedBall ho)
      have hy : Y z=Yout z := solutionMatrix_eq_outside hr hC N M m hf ho
      rw [hy,← hXo_eq ho,
        ← adjugate_eq_inv_of_det_one (detOut z (compl_subset_compl.mpr ball_subset_closedBall ho))]
      exact hm
  calc
    X z=X z*(Y z)⁻¹*Y z := (Matrix.nonsing_inv_mul_cancel_right (Y z) (X z) hYunit).symm
    _=Y z := by rw [hXY,Matrix.one_mul]

/-- Existence and uniqueness on the actual domain of the circular RHP. -/
theorem exists_circleRHPSolution_unique {a : Rates} {R : ℝ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hC : RateContour a R (circleContour c r hr))
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hN : 0<N) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a (circleContour c r hr) f N M m).det≠0) :
    ∃ Y : ℂ → BlockMatrix d, IsCircleRHPSolution a f N M m c r Y ∧
      ∀ X : ℂ → BlockMatrix d,IsCircleRHPSolution a f N M m c r X →
        EqOn X Y (sphere c r)ᶜ :=
  ⟨solutionMatrix a (circleContour c r hr) f N M m,
    solutionMatrix_isRHPSolution hr hC N M m hN hf hG,
    fun _ hX => solutionMatrix_unique hr hC N M m hN hf hG hX⟩

end InhomogeneousModels.BlockToeplitzRHP
