module

public import InhomogeneousModels.BlockToeplitzRHPNormalization
public import InhomogeneousModels.BlockToeplitzRHPMatching
public import Mathlib.Topology.Instances.Matrix

/-! The source matrix is unimodular on both analytic pieces. Matching
boundary determinants and the literal normalization yield a genuine inverse. -/
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Bornology
open scoped Topology BigOperators
namespace InhomogeneousModels.BlockToeplitzRHP

theorem tendsto_matrix_of_entries {α ι κ : Type*} {l : Filter α}
    {F : α → Matrix ι κ ℂ} {B : Matrix ι κ ℂ}
    (h : ∀ i j,Tendsto (fun z => F z i j) l (𝓝 (B i j))) :
    Tendsto F l (𝓝 B) := by
  change Tendsto (fun z => (fun i j => F z i j)) l (𝓝 fun i j => B i j)
  exact tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (h i))

theorem NormalizedAtInfinity.tendsto {d N : ℕ} {Y : ℂ → BlockMatrix d}
    (hY : NormalizedAtInfinity N Y) :
    Tendsto (fun z => Y z*inverseNormalization d N z) (cobounded ℂ) (𝓝 1) := by
  apply tendsto_matrix_of_entries
  intro i j
  have h := (hY i j).trans_tendsto tendsto_inv₀_cobounded
  have hc : Tendsto (fun _ : ℂ => (1 : BlockMatrix d) i j) (cobounded ℂ)
      (𝓝 ((1 : BlockMatrix d) i j)) := tendsto_const_nhds
  simpa only [Matrix.sub_apply,sub_add_cancel,zero_add] using h.add hc

theorem differentiableOn_det_of_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℂ → Matrix ι ι ℂ} {U : Set ℂ}
    (h : ∀ i j,DifferentiableOn ℂ (fun z => F z i j) U) :
    DifferentiableOn ℂ (fun z => (F z).det) U := by
  simp_rw [Matrix.det_apply']
  exact DifferentiableOn.fun_sum (fun σ _ =>
    (DifferentiableOn.fun_finsetProd (fun i _ => h (σ i) i)).const_mul _)

theorem det_jumpMatrix (a : Rates) {d : ℕ} (f : ℕ → BlockToeplitz.Symbol d)
    (N M m : ℕ) (z : ℂ) : (jumpMatrix a f N M m z).det=1 := by
  rw [jumpMatrix,Matrix.det_fromBlocks_zero₂₁]
  simp

theorem det_inverseNormalization (d N : ℕ) {z : ℂ} (hz : z≠0) :
    (inverseNormalization d N z).det=1 := by
  rw [inverseNormalization,Matrix.det_fromBlocks_zero₂₁]
  simp only [Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one,inv_pow]
  exact inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hz))

theorem eventually_ne_zero_cobounded : ∀ᶠ z : ℂ in cobounded ℂ,z≠0 := by
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz he
  norm_num [he] at hz

theorem eventually_outside_closedBall (c : ℂ) (r : ℝ) :
    ∀ᶠ z in cobounded ℂ,z∈(closedBall c r)ᶜ := by
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) (‖c‖+r+1)] with z hlarge hz
  have ht : ‖z‖≤‖z-c‖+‖c‖ := by
    simpa only [sub_add_cancel] using norm_add_le (z-c) c
  have hd : ‖z-c‖≤r := by simpa only [mem_closedBall,dist_eq_norm] using hz
  linarith

theorem sphere_compl_parts {c : ℂ} {r : ℝ} {z : ℂ} (hz : z∉sphere c r) :
    z∈ball c r ∨ z∈(closedBall c r)ᶜ := by
  simp only [mem_sphere] at hz
  simpa only [mem_ball,mem_compl_iff,mem_closedBall,not_le] using ne_iff_lt_or_gt.mp hz

theorem rateNodes_away_on_ball_compl {a : Rates} {R : ℝ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hC : RateContour a R (circleContour c r hr)) (N M : ℕ) :
    ∀ z∈(ball c r)ᶜ,∀ b∈rateNodes a 0 (M+N), z≠b := by
  intro z hz b hb he
  have H := rateNodes_inside hC 0 (M+N) b hb
  rw [circleContour_inside] at H
  exact hz (he.symm ▸ H)

/-- Both actual closed-side continuations of the constructed solution have
unit determinant, including the corresponding values on the contour. -/
theorem solutionMatrix_determinant_pieces {a : Rates} {R : ℝ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hC : RateContour a R (circleContour c r hr))
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hN : 0<N) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a (circleContour c r hr) f N M m).det≠0) :
    (∀ z∈closedBall c r,(insideMatrix a (circleContour c r hr) f N M m z).det=1) ∧
    (∀ z∈(ball c r)ᶜ,(outsideMatrix a (circleContour c r hr) f N M m z).det=1) := by
  let C := circleContour c r hr
  let inner := insideMatrix a C f N M m
  let outer := outsideMatrix a C f N M m
  let Y := solutionMatrix a C f N M m
  have hDi : DifferentiableOn ℂ (fun z => (inner z).det) (closedBall c r) :=
    differentiableOn_det_of_entries (fun i j => (insideMatrix_differentiableOn hC N M m hf i j).mono
      (circleRateContour_closedBall_subset hr hC))
  have hDo : DifferentiableOn ℂ (fun z => (outer z).det) (ball c r)ᶜ :=
    differentiableOn_det_of_entries (fun i j => outsideMatrix_differentiableOn a C f N M m
      (rateNodes_away_on_ball_compl hr hC N M) i j)
  have hm : EqOn (fun z => (inner z).det) (fun z => (outer z).det) (sphere c r) := by
    intro z hz
    have hz' : z∈C.trace := by simpa only [C,circleContour_trace] using hz
    change (insideMatrix a C f N M m z).det=(outsideMatrix a C f N M m z).det
    rw [matrix_boundary_jump hC f N M m hz',Matrix.det_mul,det_jumpMatrix,mul_one]
  have hNorm := (solutionMatrix_normalized hC N M m hN hf hG).tendsto
  have hdet := (show Continuous (fun A : BlockMatrix d => A.det) from
    continuous_id.matrix_det).continuousAt.tendsto.comp hNorm
  have hInf : Tendsto (fun z => (outer z).det) (cobounded ℂ) (𝓝 1) := by
    rw [← Matrix.det_one (n := BlockIndices d) (R := ℂ)]
    apply hdet.congr'
    filter_upwards [eventually_outside_closedBall c r,eventually_ne_zero_cobounded] with z hz hz0
    change (Y z*inverseNormalization d N z).det=(outer z).det
    rw [Matrix.det_mul,det_inverseNormalization d N hz0,mul_one]
    exact congrArg Matrix.det (solutionMatrix_eq_outside hr hC N M m hf hz)
  exact circle_eq_const_of_matching hr hDi.continuousOn hDo.continuousOn
    (hDi.mono ball_subset_closedBall) (hDo.mono (compl_subset_compl.mpr ball_subset_closedBall)) hm hInf

/-- In particular the displayed finite RHP matrix is invertible at each
point off the circular rate contour. -/
theorem solutionMatrix_det_eq_one {a : Rates} {R : ℝ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hC : RateContour a R (circleContour c r hr))
    {d : ℕ} [NeZero d] {f : ℕ → BlockToeplitz.Symbol d} (N M m : ℕ)
    (hN : 0<N) (hf : BlockToeplitzBridge.HolomorphicPrefix R f (m+1))
    (hG : (BlockToeplitzBridge.gram a (circleContour c r hr) f N M m).det≠0)
    {z : ℂ} (hz : z∉sphere c r) :
    (solutionMatrix a (circleContour c r hr) f N M m z).det=1 := by
  obtain ⟨hi,ho⟩ := solutionMatrix_determinant_pieces hr hC N M m hN hf hG
  rcases sphere_compl_parts hz with hb|hb
  · rw [solutionMatrix_eq_inside hr hC N M m hf hb]
    exact hi z (ball_subset_closedBall hb)
  · rw [solutionMatrix_eq_outside hr hC N M m hf hb]
    exact ho z (compl_subset_compl.mpr ball_subset_closedBall hb)

end InhomogeneousModels.BlockToeplitzRHP
