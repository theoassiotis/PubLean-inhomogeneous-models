module

public import InhomogeneousModels.VirtualArrayCorrelations
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
open scoped BigOperators Topology
open Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
namespace InhomogeneousModels.VirtualArrayCorrelations

/-- Canonical finite-box kernel, extended by zero outside its actual box. -/
def cutoffKernel (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ) (B : ℕ)
    (p q : FiniteArraySite (N+1)) : ℝ :=
  if hp : p.2 < B then if hq : q.2 < B then
    kernel a Ψ B (p.1,⟨p.2,hp⟩) (q.1,⟨q.2,hq⟩) else 0 else 0

/-- Injective-list form of the checked finite legal-array correlation law. -/
theorem finite_testPoints (a : Rates) {N B k : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (hZ : (gram a Ψ B).det ≠ 0) (sites : Fin k → FiniteArraySite (N+1))
    (hinj : Function.Injective sites) (hB : ∀ i, (sites i).2 < B) :
    (∑ z ∈ arrayBox N B, if ∀ i, finiteArrayOccupies z (sites i) then weight a Ψ z else 0) /
      (gram a Ψ B).det = Matrix.det (fun i j => cutoffKernel a Ψ B (sites i) (sites j)) := by
  let f : Fin k → DetStructures.EynardMehta.LevelSite (N+1) B :=
    fun i => ((sites i).1,⟨(sites i).2,hB i⟩)
  have hf : Function.Injective f := by
    intro i j h
    apply hinj
    exact Prod.ext (congrArg (fun p : DetStructures.EynardMehta.LevelSite (N+1) B => p.1) h)
      (congrArg (fun p : DetStructures.EynardMehta.LevelSite (N+1) B => p.2.val) h)
  have h := finite_correlations a Ψ hZ (Finset.univ.image f)
  rw [DetStructures.EynardMehta.principalMinor_testPoints _ f hf] at h
  have he (z : Array (N+1)) :
      (∀ p ∈ Finset.univ.image f, finiteArrayOccupies z (p.1,p.2.val)) ↔
      ∀ i, finiteArrayOccupies z (sites i) := by simp [f]
  have hsum : (∑ z ∈ arrayBox N B,
      if ∀ p ∈ Finset.univ.image f, finiteArrayOccupies z (p.1,p.2.val) then weight a Ψ z else 0) =
      ∑ z ∈ arrayBox N B, if ∀ i, finiteArrayOccupies z (sites i) then weight a Ψ z else 0 := by
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : ∀ i, finiteArrayOccupies z (sites i)
    · simp only [ite_eq_left hz,ite_eq_left ((he z).mpr hz)]
    · simp only [ite_eq_right hz,ite_eq_right (show ¬(∀ p ∈ Finset.univ.image f,
        finiteArrayOccupies z (p.1,p.2.val)) from fun hh => hz ((he z).mp hh))]
  rw [hsum] at h
  simpa only [cutoffKernel,dite_eq_left (hB _),f] using h

private theorem weight_summable (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (hs : Summable (fun z => |weight a Ψ z|)) : Summable (weight a Ψ) := by
  apply summable_norm_iff.mp
  simpa only [Real.norm_eq_abs] using hs

/-- Signed legal-array cutoffs converge by absolute summability; positivity
is unnecessary and no finite conditioning is introduced. -/
theorem tested_cutoff_tendsto (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (hs : Summable (fun z => |weight a Ψ z|)) (P : Array (N+1) → Prop) :
    Tendsto (fun B => ∑ z ∈ arrayBox N B, if P z then weight a Ψ z else 0) atTop
      (𝓝 (∑' z, if P z then weight a Ψ z else 0)) := by
  have ht := (weight_summable a Ψ hs).indicator {z | P z}
  have hh := ht.hasSum.comp (arrayBox_tendsto N)
  simpa only [Set.indicator,Set.mem_ofPred_eq,Function.comp_def] using hh

/-- The actual finite Gram determinant converges to the total signed mass. -/
theorem gram_det_tendsto_total (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (hs : Summable (fun z => |weight a Ψ z|)) :
    Tendsto (fun B => (gram a Ψ B).det) atTop (𝓝 (∑' z, weight a Ψ z)) := by
  have h := (weight_summable a Ψ hs).hasSum.comp (arrayBox_tendsto N)
  simpa only [Function.comp_def,gram_det_eq_cutoff] using h

theorem gram_eventually_ne_zero (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (hs : Summable (fun z => |weight a Ψ z|)) (hZ : (∑' z, weight a Ψ z) ≠ 0) :
    ∀ᶠ B in atTop, (gram a Ψ B).det ≠ 0 :=
  (gram_det_tendsto_total a Ψ hs).eventually_ne hZ

/-- Every normalized signed cutoff event converges to its countable sum. -/
theorem tested_normalized_tendsto (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (hs : Summable (fun z => |weight a Ψ z|)) (hZ : (∑' z, weight a Ψ z) ≠ 0)
    (P : Array (N+1) → Prop) :
    Tendsto (fun B => (∑ z ∈ arrayBox N B, if P z then weight a Ψ z else 0) /
      (gram a Ψ B).det) atTop (𝓝 ((∑' z, if P z then weight a Ψ z else 0) /
        ∑' z, weight a Ψ z)) :=
  (tested_cutoff_tendsto a Ψ hs P).div (gram_det_tendsto_total a Ψ hs) hZ

                                                                          
                                                                            
                                                                              
theorem correlations_of_kernel_tendsto (a : Rates) {N : ℕ} (Ψ : Fin (N+1) → ℕ → ℝ)
    (hs : Summable (fun z => |weight a Ψ z|)) (hZ : (∑' z, weight a Ψ z) ≠ 0)
    (K : FiniteArraySite (N+1) → FiniteArraySite (N+1) → ℝ)
    (hK : ∀ p q, Tendsto (fun B => cutoffKernel a Ψ B p q) atTop (𝓝 (K p q)))
    {k : ℕ} (sites : Fin k → FiniteArraySite (N+1)) (hinj : Function.Injective sites) :
    (∑' z, if ∀ i, finiteArrayOccupies z (sites i) then weight a Ψ z else 0) /
      (∑' z, weight a Ψ z) = Matrix.det (fun i j => K (sites i) (sites j)) := by
  have ht := tested_normalized_tendsto a Ψ hs hZ (fun z => ∀ i, finiteArrayOccupies z (sites i))
  have hm : Tendsto (fun B => Matrix.of (fun i j => cutoffKernel a Ψ B (sites i) (sites j)))
      atTop (𝓝 (Matrix.of (fun i j => K (sites i) (sites j)))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact hK (sites i) (sites j)
  have hd := continuous_id.matrix_det.continuousAt.tendsto.comp hm
  have hbounds : ∀ᶠ B in atTop, ∀ i, (sites i).2 < B := by
    rw [eventually_all]
    intro i
    exact eventually_gt_atTop _
  have hte := ht.congr' (show _ =ᶠ[atTop]
      (fun B => Matrix.det (fun i j => cutoffKernel a Ψ B (sites i) (sites j))) from by
    filter_upwards [gram_eventually_ne_zero a Ψ hs hZ,hbounds] with B hB hb
    convert finite_testPoints a Ψ hB sites hinj hb using 1
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    congr 1)
  have he := tendsto_nhds_unique hte hd
  convert he using 1
  · congr 1
    apply tsum_congr
    intro z
    congr 1
  · rfl

end InhomogeneousModels.VirtualArrayCorrelations
