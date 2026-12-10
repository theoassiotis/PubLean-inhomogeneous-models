module
public import DetStructures.Correlations.Cutoff
public import Mathlib.Topology.Instances.Matrix

/-! Finite-cutoff determinant identities pass to a countable full-array law
when their actual kernels converge entry by entry. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter
namespace DetStructures.CorrelationReduction

theorem determinant_eq_of_cutoff {N k : ℕ} {w : State N → ℝ}
    (hw : CountingProbability w) (P : State N → Prop)
    (M : ℕ → Matrix (Fin k) (Fin k) ℂ) (Mlim : Matrix (Fin k) (Fin k) ℂ)
    (hfinite : ∀ᶠ B in atTop, (cutoffProbability w P B : ℂ) = (M B).det)
    (hlim : ∀ i j, Tendsto (fun B => M B i j) atTop (𝓝 (Mlim i j))) :
    ((∑' a : State N, if P a then w a else 0 : ℝ) : ℂ) = Mlim.det := by
  have hM : Tendsto M atTop (𝓝 Mlim) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hlim i j
  have hdet : Tendsto (fun B => (M B).det) atTop (𝓝 Mlim.det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp hM
  have hprob : Tendsto (fun B => (cutoffProbability w P B : ℂ)) atTop
      (𝓝 ((∑' a : State N, if P a then w a else 0 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (cutoffProbability_tendsto hw P)
  exact tendsto_nhds_unique (hprob.congr' hfinite) hdet

/-- The scalar cutoff-to-determinant closure for literal finite occupancy events. -/
theorem finite_correlation_of_cutoff {N k : ℕ} {w : State N → ℝ}
    (hw : CountingProbability w) (z : Fin k → Point)
    (Kcut : ℕ → Point → Point → ℂ) (K : Point → Point → ℂ)
    (hfinite : ∀ᶠ B in atTop,
      (cutoffProbability w (fun a => ∀ i, finiteOccupied a (z i)) B : ℂ) =
        Matrix.det (fun i j => Kcut B (z i) (z j)))
    (hlim : ∀ i j, Tendsto (fun B => Kcut B (z i) (z j)) atTop (𝓝 (K (z i) (z j)))) :
    ((∑' a : State N, if ∀ i, finiteOccupied a (z i) then w a else 0 : ℝ) : ℂ) =
      Matrix.det (fun i j => K (z i) (z j)) := by
  apply Eq.trans ?_ (determinant_eq_of_cutoff hw (fun a => ∀ i, finiteOccupied a (z i))
    (fun B i j => Kcut B (z i) (z j)) (fun i j => K (z i) (z j)) hfinite hlim)
  congr 1
  apply tsum_congr
  intro a
  by_cases h : ∀ i, finiteOccupied a (z i) <;> simp [h]

end DetStructures.CorrelationReduction
