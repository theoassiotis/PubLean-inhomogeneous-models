module

public import InhomogeneousModels.MixedPackedLawFinite
public import InhomogeneousModels.DiscreteArrayProcess

/-! A reusable probability extension for a consistent countable family of
legal finite-array laws. Disintegration supplies adjacent-depth conditional
laws; the checked countable trajectory construction supplies an actual tower.
The existing legal-array path decoder is reused on constant time traces. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Preorder Set
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels
namespace MixedPackedLaw
namespace ArrayTower

abbrev Tower := (N : ℕ) → Array N

variable (μ : (N : ℕ) → Measure (Array N)) [∀ N, IsProbabilityMeasure (μ N)]

def extension (N : ℕ) : Kernel (Array N) (Array (N+1)) :=
  condDistrib id arrayPrefix (μ (N+1))

instance extension_markov (N : ℕ) : IsMarkovKernel (extension μ N) := by
  unfold extension
  infer_instance

def depthKernel (N : ℕ) : Kernel ((i : Finset.Iic N) → Array i.val) (Array (N+1)) :=
  (extension μ N).comap (fun x => x ⟨N,Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

instance depthKernel_markov (N : ℕ) : IsMarkovKernel (depthKernel μ N) := by
  unfold depthKernel
  infer_instance

theorem depthKernel_apply (N : ℕ) (x : (i : Finset.Iic N) → Array i.val) :
    depthKernel μ N x = extension μ N (x ⟨N,Finset.mem_Iic.mpr le_rfl⟩) := rfl

def towerMeasure : Measure Tower := Kernel.trajMeasure (μ 0) (depthKernel μ)

instance towerMeasure_probability : IsProbabilityMeasure (towerMeasure μ) := by
  unfold towerMeasure
  infer_instance

def Consistent : Prop := ∀ N, (μ (N+1)).map arrayPrefix = μ N

variable {μ}

theorem extension_comp (hμ : Consistent μ) (N : ℕ) :
    extension μ N ∘ₘ μ N = μ (N+1) := by
  have h := condDistrib_comp_map (μ := μ (N+1)) (X := arrayPrefix) (Y := id)
    (measurable_of_countable arrayPrefix).aemeasurable aemeasurable_id
  rw [hμ N, Measure.map_id] at h
  exact h

theorem towerMeasure_succ (N : ℕ) :
    (towerMeasure μ).map (fun x => x (N+1)) =
      extension μ N ∘ₘ (towerMeasure μ).map (fun x => x N) := by
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun N => Array N) (μ₀ := μ 0) (κ := depthKernel μ) (a := N)
  have hs := congrArg Measure.snd h
  rw [Measure.snd_compProd, Measure.snd_map_prodMk (by fun_prop) (by fun_prop)] at hs
  change depthKernel μ N ∘ₘ (towerMeasure μ).map (frestrictLe N) =
    (towerMeasure μ).map (fun x => x (N+1)) at hs
  rw [← hs]
  change ((towerMeasure μ).map (frestrictLe N)).bind
      (fun x => extension μ N (x ⟨N,Finset.mem_Iic.mpr le_rfl⟩)) =
    ((towerMeasure μ).map (fun x => x N)).bind (extension μ N)
  have hb := Measure.bind_map (m := (towerMeasure μ).map (frestrictLe N))
    (f := fun x : (i : Finset.Iic N) → Array i.val => x ⟨N,Finset.mem_Iic.mpr le_rfl⟩)
    (g := extension μ N) (measurable_pi_apply _).aemeasurable (extension μ N).aemeasurable
  rw [← hb, Measure.map_map
    (g := fun x : (i : Finset.Iic N) → Array i.val => x ⟨N,Finset.mem_Iic.mpr le_rfl⟩)
    (f := (frestrictLe N : Tower → _)) (measurable_pi_apply _) (measurable_frestrictLe N)]
  rfl

theorem towerMeasure_marginal (hμ : Consistent μ) (N : ℕ) :
    (towerMeasure μ).map (fun x => x N) = μ N := by
  induction N with
  | zero =>
    apply Measure.ext_of_singleton
    intro x
    have hx : ({x} : Set (Array 0)) = univ := by
      ext y
      simp [Subsingleton.elim y x]
    simp only [hx, measure_univ]
  | succ N ih => rw [towerMeasure_succ, ih, extension_comp hμ]

theorem towerMeasure_coherent_step (hμ : Consistent μ) (N : ℕ) :
    ∀ᵐ x ∂towerMeasure μ, arrayPrefix (x (N+1)) = x N := by
  have hjoint : μ N ⊗ₘ extension μ N =
      (μ (N+1)).map (fun y => (arrayPrefix y,y)) := by
    have h := compProd_map_condDistrib (μ := μ (N+1)) (X := arrayPrefix) (Y := id)
      (measurable_of_countable arrayPrefix).aemeasurable aemeasurable_id
    rw [hμ N] at h
    exact h
  have hext : ∀ᵐ z ∂μ N ⊗ₘ extension μ N, arrayPrefix z.2 = z.1 := by
    rw [hjoint]
    apply (ae_map_iff (f := fun y : Array (N+1) => (arrayPrefix y,y))
      (p := fun z : Array N × Array (N+1) => arrayPrefix z.2 = z.1)
      (measurable_of_countable _).aemeasurable (Set.to_countable _ |>.measurableSet)).2
    exact Filter.Eventually.of_forall fun _ => rfl
  have hcond := Measure.ae_ae_of_ae_compProd hext
  have hpref : ((towerMeasure μ).map (frestrictLe N)).map
      (fun x : (i : Finset.Iic N) → Array i.val => x ⟨N,Finset.mem_Iic.mpr le_rfl⟩) = μ N := by
    rw [Measure.map_map
      (g := fun x : (i : Finset.Iic N) → Array i.val => x ⟨N,Finset.mem_Iic.mpr le_rfl⟩)
      (f := (frestrictLe N : Tower → _)) (measurable_pi_apply _) (measurable_frestrictLe N)]
    exact towerMeasure_marginal hμ N
  have hcond' : ∀ᵐ x ∂(towerMeasure μ).map (frestrictLe N),
      ∀ᵐ y ∂depthKernel μ N x, arrayPrefix y = x ⟨N,Finset.mem_Iic.mpr le_rfl⟩ := by
    simp only [depthKernel_apply]
    have hcondmap : ∀ᵐ b ∂((towerMeasure μ).map (frestrictLe N)).map
        (fun x : (i : Finset.Iic N) → Array i.val => x ⟨N,Finset.mem_Iic.mpr le_rfl⟩),
        ∀ᵐ y ∂extension μ N b, arrayPrefix y = b := by
      rw [hpref]
      exact hcond
    exact ae_of_ae_map (measurable_pi_apply _).aemeasurable hcondmap
  have hprod := Measure.ae_compProd_of_ae_ae
    (p := fun z : ((i : Finset.Iic N) → Array i.val) × Array (N+1) =>
      arrayPrefix z.2 = z.1 ⟨N,Finset.mem_Iic.mpr le_rfl⟩)
    (measurableSet_eq_fun ((measurable_of_countable arrayPrefix).comp measurable_snd)
      ((measurable_pi_apply _).comp measurable_fst)) hcond'
  rw [towerMeasure, Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure] at hprod
  exact ae_of_ae_map (by fun_prop) hprod

theorem towerMeasure_coherent (hμ : Consistent μ) :
    ∀ᵐ x ∂towerMeasure μ, ∀ N, arrayPrefix (x (N+1)) = x N := by
  rw [ae_all_iff]
  exact towerMeasure_coherent_step hμ

def constantTraces (x : Tower) : DiscreteArrayProcess.TraceDepthTrajectory := fun N _ => x N

theorem constantTraces_measurable : Measurable constantTraces := by
  exact Measurable.of_eval fun N => Measurable.of_eval fun _ => measurable_pi_apply N

def decode (x : Tower) : InfiniteArray := DiscreteArrayProcess.depthPathToArray (constantTraces x) 0

theorem decode_measurable : Measurable decode :=
  (measurable_pi_apply 0).comp (DiscreteArrayProcess.measurable_depthPathToArray.comp constantTraces_measurable)

theorem truncate_decode (x : Tower) (hx : ∀ N, arrayPrefix (x (N+1)) = x N) (N : ℕ) :
    (decode x).truncate N = x N := by
  have hc : DiscreteArrayProcess.Coherent (constantTraces x) := by
    intro M
    funext t
    exact hx M
  exact DiscreteArrayProcess.truncate_depthPathToArray hc 0 N

theorem truncate_measurable (N : ℕ) : Measurable (fun z : InfiniteArray => z.truncate N) :=
  measurable_iff_comap_le.mpr (le_iSup (fun M : ℕ =>
    MeasurableSpace.comap (fun z : InfiniteArray => z.truncate M) ⊤) N)

variable (μ)

                                                                            
def limitMeasure : Measure InfiniteArray := (towerMeasure μ).map decode

instance limitMeasure_probability : IsProbabilityMeasure (limitMeasure μ) := by
  unfold limitMeasure
  infer_instance

theorem limitMeasure_marginal (hμ : Consistent μ) (N : ℕ) :
    (limitMeasure μ).map (fun z => z.truncate N) = μ N := by
  rw [limitMeasure, Measure.map_map (truncate_measurable N) decode_measurable]
  calc
    _ = (towerMeasure μ).map (fun x => x N) := Measure.map_congr (by
      filter_upwards [towerMeasure_coherent hμ] with x hx
      exact truncate_decode x hx N)
    _ = μ N := towerMeasure_marginal hμ N

end ArrayTower
end MixedPackedLaw
end InhomogeneousModels
