module
public import DetStructures.PackedDeterminantalLaw
public import DetStructures.Main.CanonicalLaw
public import DetStructures.CountableEnsemble.KernelLimit
public import DetStructures.Correlations.FromCutoff
public import DetStructures.KernelAssembly
public import DetStructures.DeterminantalDensity.FiniteModel.Correlations

                                                                     
                                                                       
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped BigOperators Topology
open Filter MeasureTheory
namespace DetStructures

/-- Conditional final assembly from actual packed-law cutoff correlations
and the pointwise limit of that same finite model kernel. -/
theorem theorem17_of_cutoff
    (Kcut : Environment → ℝ → ℝ → ℕ → ℕ → Point → Point → ℂ)
    (hfinite : ∀ (E : Environment) (t : ℝ), 0 ≤ t → ∀ R : ℝ, E.upper < R →
      ∀ (N k : ℕ), 0 < k → ∀ z : Fin k → Point,
        Function.Injective z → (∀ i, (z i).1.val ≤ N) → ∀ B,
        0 < CorrelationReduction.cutoffMass (pushBlock E N t (packed N)) B →
        (CorrelationReduction.cutoffProbability (pushBlock E N t (packed N))
          (fun a => ∀ i, CorrelationReduction.finiteOccupied a (z i)) B : ℂ) =
          Matrix.det (fun i j => Kcut E t R N B (z i) (z j)))
    (hlim : ∀ (E : Environment) (t : ℝ), 0 ≤ t → ∀ R r : ℝ, GoodContours E R r →
      ∀ N u v, u.1.val ≤ N → v.1.val ≤ N →
        Tendsto (fun B => Kcut E t R N B u v) atTop (𝓝 (KA.assembledKernel E t R r u v))) :
    Theorem17 := by
  intro E t ht
  refine ⟨packedLaw_exists_unique E t ht, ?_⟩
  intro μ hμ R r hC
  apply CorrelationReduction.correlations_of_cutoff ht hμ (Kcut E t R) (kernel E t R r)
  · exact hfinite E t ht R hC.1
  · intro N u v hu hv
    rw [← KA.assembledKernel_eq_kernel E t R r hC u v]
    exact hlim E t ht R r hC N u v hu hv

                                                                         
                                                           
theorem theorem17_of_model_cutoff
    (hfinite : ∀ (E : Environment) (t : ℝ), 0 ≤ t → ∀ R : ℝ, E.upper < R →
      ∀ N B : ℕ, ∀ {k : ℕ}, ∀ z : Fin k → Point, Function.Injective z →
        (∀ i, (z i).1.val ≤ N) →
        0 < CorrelationReduction.cutoffMass (DeterminantalDensity.FiniteModel.arrayDensity E t N) B →
        (CorrelationReduction.cutoffProbability (DeterminantalDensity.FiniteModel.arrayDensity E t N)
          (fun a => ∀ i, CorrelationReduction.finiteOccupied a (z i)) B : ℂ) =
          Matrix.det (fun i j => DeterminantalDensity.FiniteModel.modelCutoffKernel E t R N B (z i) (z j))) :
    Theorem17 := by
  apply theorem17_of_cutoff DeterminantalDensity.FiniteModel.modelCutoffKernel
  · intro E t ht R hR N k hk z hinj hz B hcut
    have hm : 0 < CorrelationReduction.cutoffMass
        (DeterminantalDensity.FiniteModel.arrayDensity E t N) B := by
      rw [packed_arrayDensity_eq_pushBlock E t ht N]
      exact hcut
    have h := hfinite E t ht R hR N B z hinj hz hm
    rw [packed_arrayDensity_eq_pushBlock E t ht N] at h
    exact h
  · intro E t ht R r hC N u v hu hv
    rw [KA.assembledKernel_eq_kernel E t R r hC u v]
    exact CountableEnsemble.modelCutoffKernel_tendsto E t ht R r hC N u v hu hv

                                                                            
                                                                             
theorem theorem17 : Theorem17 :=
  theorem17_of_model_cutoff DeterminantalDensity.FiniteModel.cutoffProbability_eq_det

end DetStructures
