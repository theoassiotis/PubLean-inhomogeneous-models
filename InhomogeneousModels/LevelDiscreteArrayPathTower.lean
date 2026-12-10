module

public import InhomogeneousModels.DiscreteArrayProcess

/-! A reusable countable projective tower of probability laws on standard
Borel spaces. It is used here for whole finite-depth array trajectories,
so consistency covers all times simultaneously. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Preorder Set
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

namespace InhomogeneousModels.LevelDiscreteArrayPath.ProjectiveTower

variable {S : ℕ → Type*} [∀ N, MeasurableSpace (S N)] [∀ N, StandardBorelSpace (S N)]
  [∀ N, Nonempty (S N)]

abbrev Tower (S : ℕ → Type*) := (N : ℕ) → S N

variable (μ : (N : ℕ) → Measure (S N)) [∀ N, IsProbabilityMeasure (μ N)]
  (π : (N : ℕ) → S (N+1) → S N)

def extension (N : ℕ) : Kernel (S N) (S (N+1)) := condDistrib id (π N) (μ (N+1))

instance extension_markov (N : ℕ) : IsMarkovKernel (extension μ π N) := by
  unfold extension
  infer_instance

def depthKernel (N : ℕ) : Kernel ((i : Finset.Iic N) → S i.val) (S (N+1)) :=
  (extension μ π N).comap (fun x => x ⟨N,Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

instance depthKernel_markov (N : ℕ) : IsMarkovKernel (depthKernel μ π N) := by
  unfold depthKernel
  infer_instance

theorem depthKernel_apply (N : ℕ) (x : (i : Finset.Iic N) → S i.val) :
    depthKernel μ π N x = extension μ π N (x ⟨N,Finset.mem_Iic.mpr le_rfl⟩) := rfl

def measure : Measure (Tower S) := Kernel.trajMeasure (μ 0) (depthKernel μ π)

instance measure_probability : IsProbabilityMeasure (measure μ π) := by
  unfold measure
  infer_instance

def Consistent : Prop := ∀ N, (μ (N+1)).map (π N) = μ N

variable {μ π} (hπ : ∀ N, Measurable (π N))

include hπ in
theorem extension_comp (hμ : Consistent μ π) (N : ℕ) :
    extension μ π N ∘ₘ μ N = μ (N+1) := by
  have h := condDistrib_comp_map (μ := μ (N+1)) (X := π N) (Y := id)
    (hπ N).aemeasurable aemeasurable_id
  rw [hμ N,Measure.map_id] at h
  exact h

theorem measure_succ (N : ℕ) :
    (measure μ π).map (fun x => x (N+1)) = extension μ π N ∘ₘ (measure μ π).map (fun x => x N) := by
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := S) (μ₀ := μ 0) (κ := depthKernel μ π) (a := N)
  have hs := congrArg Measure.snd h
  rw [Measure.snd_compProd,Measure.snd_map_prodMk (by fun_prop) (by fun_prop)] at hs
  change depthKernel μ π N ∘ₘ (measure μ π).map (frestrictLe N) =
    (measure μ π).map (fun x => x (N+1)) at hs
  rw [← hs]
  change ((measure μ π).map (frestrictLe N)).bind
      (fun x => extension μ π N (x ⟨N,Finset.mem_Iic.mpr le_rfl⟩)) =
    ((measure μ π).map (fun x => x N)).bind (extension μ π N)
  have hb := Measure.bind_map (m := (measure μ π).map (frestrictLe N))
    (f := fun x : (i : Finset.Iic N) → S i.val => x ⟨N,Finset.mem_Iic.mpr le_rfl⟩)
    (g := extension μ π N) (measurable_pi_apply _).aemeasurable (extension μ π N).aemeasurable
  rw [← hb,Measure.map_map
    (g := fun x : (i : Finset.Iic N) → S i.val => x ⟨N,Finset.mem_Iic.mpr le_rfl⟩)
    (f := (frestrictLe N : Tower S → _)) (measurable_pi_apply _) (measurable_frestrictLe N)]
  rfl

include hπ in
theorem measure_marginal [Subsingleton (S 0)] (hμ : Consistent μ π) (N : ℕ) :
    (measure μ π).map (fun x => x N) = μ N := by
  induction N with
  | zero =>
    apply Measure.ext_of_singleton
    intro x
    have hx : ({x} : Set (S 0)) = univ := by ext y; simp [Subsingleton.elim y x]
    simp only [hx,measure_univ]
  | succ N ih => rw [measure_succ,ih,extension_comp hπ hμ]

include hπ in
theorem measure_coherent_step [Subsingleton (S 0)] (hμ : Consistent μ π) (N : ℕ) :
    ∀ᵐ x ∂measure μ π, π N (x (N+1)) = x N := by
  have hjoint : μ N ⊗ₘ extension μ π N = (μ (N+1)).map (fun y => (π N y,y)) := by
    have h := compProd_map_condDistrib (μ := μ (N+1)) (X := π N) (Y := id)
      (hπ N).aemeasurable aemeasurable_id
    rw [hμ N] at h
    exact h
  have hext : ∀ᵐ z ∂μ N ⊗ₘ extension μ π N, π N z.2 = z.1 := by
    rw [hjoint]
    apply (ae_map_iff (f := fun y : S (N+1) => (π N y,y))
      (p := fun z : S N × S (N+1) => π N z.2 = z.1)
      ((hπ N).prod measurable_id).aemeasurable
      (measurableSet_eq_fun ((hπ N).comp measurable_snd) measurable_fst)).2
    exact Filter.Eventually.of_forall fun _ => rfl
  have hcond := Measure.ae_ae_of_ae_compProd hext
  have hpref : ((measure μ π).map (frestrictLe N)).map
      (fun x : (i : Finset.Iic N) → S i.val => x ⟨N,Finset.mem_Iic.mpr le_rfl⟩) = μ N := by
    rw [Measure.map_map
      (g := fun x : (i : Finset.Iic N) → S i.val => x ⟨N,Finset.mem_Iic.mpr le_rfl⟩)
      (f := (frestrictLe N : Tower S → _)) (measurable_pi_apply _) (measurable_frestrictLe N)]
    exact measure_marginal hπ hμ N
  have hcond' : ∀ᵐ x ∂(measure μ π).map (frestrictLe N),
      ∀ᵐ y ∂depthKernel μ π N x, π N y = x ⟨N,Finset.mem_Iic.mpr le_rfl⟩ := by
    simp only [depthKernel_apply]
    have hcondmap : ∀ᵐ z ∂((measure μ π).map (frestrictLe N)).map
        (fun x : (i : Finset.Iic N) → S i.val => x ⟨N,Finset.mem_Iic.mpr le_rfl⟩),
        ∀ᵐ y ∂extension μ π N z, π N y = z := by
      rw [hpref]
      exact hcond
    exact ae_of_ae_map (measurable_pi_apply _).aemeasurable hcondmap
  have hprod := Measure.ae_compProd_of_ae_ae
    (p := fun z : ((i : Finset.Iic N) → S i.val) × S (N+1) => π N z.2 = z.1 ⟨N,Finset.mem_Iic.mpr le_rfl⟩)
    (measurableSet_eq_fun ((hπ N).comp measurable_snd) ((measurable_pi_apply _).comp measurable_fst)) hcond'
  rw [measure,Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure] at hprod
  exact ae_of_ae_map (by fun_prop) hprod

include hπ in
theorem measure_coherent [Subsingleton (S 0)] (hμ : Consistent μ π) :
    ∀ᵐ x ∂measure μ π, ∀ N, π N (x (N+1)) = x N := by
  rw [ae_all_iff]
  exact measure_coherent_step hπ hμ

end InhomogeneousModels.LevelDiscreteArrayPath.ProjectiveTower
