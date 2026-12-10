module

public import InhomogeneousModels.VirtualArrayCorrelationsLimit
public import DetStructures.CountableEnsemble.KernelLimit.ModelEntries

@[expose] public section
open scoped BigOperators Topology
open Filter DetStructures.EynardMehta
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace InhomogeneousModels.VirtualArrayCorrelations

/-- Finite propagation of an arbitrary real terminal family from a physical
array level to the top. This is an actual partial sum, not a limit premise. -/
def propagated (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ) (B : ℕ)
    (p : FiniteArraySite (N+1)) (i : Fin (N+1)) : ℝ :=
  ∑ x ∈ Finset.range B,
    DetStructures.CV.spatialConvolution a.toDetEnvironment (N-p.1.val) p.2 x * Ψ i x

def entrance (a : Rates) {N : ℕ} (i : Fin (N+1)) (p : FiniteArraySite (N+1)) : ℝ :=
  if i.val ≤ p.1.val then
    DetStructures.CV.virtualConvolution a.toDetEnvironment (p.1.val-i.val) p.2 else 0

def chronological (a : Rates) {N : ℕ} (p q : FiniteArraySite (N+1)) : ℝ :=
  if p.1.val < q.1.val then
    DetStructures.CV.spatialConvolution a.toDetEnvironment (q.1.val-p.1.val) p.2 q.2 else 0

private theorem extendedKernel_apply {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (W : Matrix β β ℝ) (U : Matrix α β ℝ)
    (V : Matrix β α ℝ) (p q : β) :
    extendedKernel W U V p q = -((1-W)⁻¹*W) p q +
      ∑ i, ∑ j, ((1-W)⁻¹*V) p i * (extendedGram W U V)⁻¹ i j * (U*(1-W)⁻¹) j q := by
  unfold extendedKernel
  rw [Matrix.mul_add,Matrix.mul_neg]
  have he : (1-W)⁻¹ * (V * (extendedGram W U V)⁻¹ * U * (1-W)⁻¹) =
      ((1-W)⁻¹ * V) * (extendedGram W U V)⁻¹ * (U*(1-W)⁻¹) := by
    simp only [Matrix.mul_assoc]
  rw [Matrix.add_apply,Matrix.neg_apply,he,Matrix.mul_apply]
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The actual finite virtual kernel, expanded into scalar propagation,
the actual Gram inverse, and the unmodified virtual entrance history. -/
theorem kernel_expand (a : Rates) {N B : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (p q : LevelSite (N+1) B) :
    kernel a Ψ B p q = -chronological a (p.1,p.2.val) (q.1,q.2.val) +
      ∑ i : Fin (N+1), ∑ j : Fin (N+1),
        propagated a Ψ B (p.1,p.2.val) i * (gram a Ψ B)⁻¹ i j * entrance a j (q.1,q.2.val) := by
  let W := blockTransfer (N := N+1) (DetStructures.DeterminantalDensity.FiniteModel.phi a.toDetEnvironment B)
  let U := blockInjection (N := N+1) (DetStructures.DeterminantalDensity.FiniteModel.virtual a.toDetEnvironment B)
  let V := blockTerminal (terminal Ψ B)
  have hneg : ((1-W)⁻¹*W) p q = chronological a (p.1,p.2.val) (q.1,q.2.val) :=
    DetStructures.CountableEnsemble.model_resolvent_transfer a.toDetEnvironment (N+1) B p q
  have hhist (j : Fin (N+1)) : (U*(1-W)⁻¹) j q = entrance a j (q.1,q.2.val) :=
    DetStructures.CountableEnsemble.model_history_apply a.toDetEnvironment (N+1) B j q
  have hprop (i : Fin (N+1)) : ((1-W)⁻¹*V) p i = propagated a Ψ B (p.1,p.2.val) i := by
    have h := DetStructures.CountableEnsemble.spatial_resolvent_terminal
      a.toDetEnvironment N B (terminal Ψ B) p i
    change _ = ∑ x ∈ Finset.range B,
      DetStructures.CV.spatialConvolution a.toDetEnvironment (N-p.1.val) p.2.val x * Ψ i x
    calc
      _ = ∑ x : Fin B, DetStructures.CV.spatialConvolution a.toDetEnvironment
          (N-p.1.val) p.2.val x.val * Ψ i x.val := h
      _ = _ := Fin.sum_univ_eq_sum_range (fun x : ℕ =>
        DetStructures.CV.spatialConvolution a.toDetEnvironment (N-p.1.val) p.2.val x * Ψ i x) B
  have hg : extendedGram W U V = gram a Ψ B :=
    extendedGram_eq_virtualBasis _ _ _
  change extendedKernel W U V p q = _
  rw [extendedKernel_apply,hneg,hg]
  simp_rw [hhist,hprop]

/-- The actual finite Gram entries are the partial terminal pairings with
the descending-degree virtual basis, including their exact index order. -/
theorem gram_apply (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ) (B : ℕ)
    (i j : Fin (N+1)) :
    gram a Ψ B i j = ∑ x ∈ Finset.range B,
      DetStructures.CV.virtualConvolution a.toDetEnvironment i.rev.val x * Ψ j x := by
  unfold gram
  simp only [Matrix.mul_apply,DetStructures.DeterminantalDensity.FiniteModel.virtualBasis_apply,terminal]
  exact Fin.sum_univ_eq_sum_range (fun x : ℕ =>
    DetStructures.CV.virtualConvolution a.toDetEnvironment i.rev.val x * Ψ j x) B

/-- Scalar terminal pairings imply convergence of the actual Gram matrix. -/
theorem gram_tendsto (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (G : Matrix (Fin (N+1)) (Fin (N+1)) ℝ)
    (hG : ∀ i j, HasSum (fun x => DetStructures.CV.virtualConvolution a.toDetEnvironment i.rev.val x * Ψ j x)
      (G i j)) : Tendsto (gram a Ψ) atTop (𝓝 G) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simpa only [gram_apply] using (hG i j).tendsto_sum_nat

/-- Matrix inversion requires only the explicit nonzero limiting determinant. -/
theorem gram_inv_tendsto (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (G : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hdet : G.det ≠ 0)
    (hG : ∀ i j, HasSum (fun x => DetStructures.CV.virtualConvolution a.toDetEnvironment i.rev.val x * Ψ j x)
      (G i j)) : Tendsto (fun B => (gram a Ψ B)⁻¹) atTop (𝓝 G⁻¹) := by
  have hi : ContinuousAt (Ring.inverse : ℝ → ℝ) G.det := by
    have he : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
    rw [he]
    exact continuousAt_inv₀ hdet
  exact (continuousAt_matrix_inv G hi).tendsto.comp (gram_tendsto a Ψ G hG)

/-- The scalar-input limiting resolvent/Gram kernel. All finite-rank factors
are explicit and independent of the correlation conclusion. -/
def limitKernel (a : Rates) {N : ℕ}
    (G : Matrix (Fin (N+1)) (Fin (N+1)) ℝ)
    (F : FiniteArraySite (N+1) → Fin (N+1) → ℝ)
    (p q : FiniteArraySite (N+1)) : ℝ :=
  -chronological a p q + ∑ i : Fin (N+1), ∑ j : Fin (N+1), F p i * G⁻¹ i j * entrance a j q

/-- Actual cutoff-kernel convergence from scalar pairings and terminal
propagation. No analytic model result or correlation identity is assumed. -/
theorem cutoffKernel_tendsto (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (G : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hdet : G.det ≠ 0)
    (F : FiniteArraySite (N+1) → Fin (N+1) → ℝ)
    (hG : ∀ i j, HasSum (fun x => DetStructures.CV.virtualConvolution a.toDetEnvironment i.rev.val x * Ψ j x)
      (G i j))
    (hF : ∀ p i, HasSum (fun x => DetStructures.CV.spatialConvolution a.toDetEnvironment
      (N-p.1.val) p.2 x * Ψ i x) (F p i))
    (p q : FiniteArraySite (N+1)) :
    Tendsto (fun B => cutoffKernel a Ψ B p q) atTop (𝓝 (limitKernel a G F p q)) := by
  have hginv := gram_inv_tendsto a Ψ G hdet hG
  have hp (i : Fin (N+1)) : Tendsto (fun B => propagated a Ψ B p i) atTop (𝓝 (F p i)) :=
    (hF p i).tendsto_sum_nat
  have hl : Tendsto (fun B => -chronological a p q +
      ∑ i : Fin (N+1), ∑ j : Fin (N+1),
        propagated a Ψ B p i * (gram a Ψ B)⁻¹ i j * entrance a j q)
      atTop (𝓝 (limitKernel a G F p q)) := by
    apply tendsto_const_nhds.add
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    have hij := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hginv i) j
    exact ((hp i).mul hij).mul_const (entrance a j q)
  apply hl.congr'
  filter_upwards [eventually_gt_atTop p.2,eventually_gt_atTop q.2] with B hpB hqB
  simp only [cutoffKernel,dite_eq_left hpB,dite_eq_left hqB]
  exact (kernel_expand a Ψ (p.1,⟨p.2,hpB⟩) (q.1,⟨q.2,hqB⟩)).symm

/-- Absolute summability identifies the total signed mass with the limiting
Gram determinant. Thus nonsingularity is a scalar-basis condition, not a
hidden probability normalization. -/
theorem total_eq_gram_det (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (hs : Summable (fun z => |weight a Ψ z|))
    (G : Matrix (Fin (N+1)) (Fin (N+1)) ℝ)
    (hG : ∀ i j, HasSum (fun x => DetStructures.CV.virtualConvolution a.toDetEnvironment i.rev.val x * Ψ j x)
      (G i j)) : (∑' z, weight a Ψ z) = G.det := by
  have hg := continuous_id.matrix_det.continuousAt.tendsto.comp (gram_tendsto a Ψ G hG)
  exact tendsto_nhds_unique (gram_det_tendsto_total a Ψ hs) hg

/-- Complete general signed countable varying-cardinality formula, with
only absolute summability, scalar pairings, scalar propagation, and an
invertible limiting Gram as external/model-specific inputs. -/
theorem correlations_of_scalar_inputs (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (hs : Summable (fun z => |weight a Ψ z|))
    (G : Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hdet : G.det ≠ 0)
    (F : FiniteArraySite (N+1) → Fin (N+1) → ℝ)
    (hG : ∀ i j, HasSum (fun x => DetStructures.CV.virtualConvolution a.toDetEnvironment i.rev.val x * Ψ j x)
      (G i j))
    (hF : ∀ p i, HasSum (fun x => DetStructures.CV.spatialConvolution a.toDetEnvironment
      (N-p.1.val) p.2 x * Ψ i x) (F p i))
    {k : ℕ} (sites : Fin k → FiniteArraySite (N+1)) (hinj : Function.Injective sites) :
    (∑' z, if ∀ i, finiteArrayOccupies z (sites i) then weight a Ψ z else 0) / G.det =
      Matrix.det (fun i j => limitKernel a G F (sites i) (sites j)) := by
  have hZ : (∑' z, weight a Ψ z) ≠ 0 := by rw [total_eq_gram_det a Ψ hs G hG]; exact hdet
  have h := correlations_of_kernel_tendsto a Ψ hs hZ (limitKernel a G F)
    (cutoffKernel_tendsto a Ψ G hdet F hG hF) sites hinj
  rwa [total_eq_gram_det a Ψ hs G hG] at h

end InhomogeneousModels.VirtualArrayCorrelations
