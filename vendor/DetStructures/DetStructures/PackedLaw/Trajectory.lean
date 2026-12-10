module

public import DetStructures.PackedLaw.Finite
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! A countable depth trajectory of the consistent finite packed laws. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal
namespace DetStructures

abbrev DepthTrajectory := (N : ℕ) → State N

def packedExtension (E : Environment) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    Kernel (State N) (State (N + 1)) :=
  condDistrib id (project N) (finitePackedMeasure E t ht (N + 1))

instance packedExtension_isMarkovKernel (E : Environment) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    IsMarkovKernel (packedExtension E t ht N) := by
  unfold packedExtension
  infer_instance

def packedDepthKernel (E : Environment) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    Kernel ((i : Finset.Iic N) → State i.val) (State (N + 1)) :=
  (packedExtension E t ht N).comap (fun x => x ⟨N, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

instance packedDepthKernel_isMarkovKernel (E : Environment) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    IsMarkovKernel (packedDepthKernel E t ht N) := by
  unfold packedDepthKernel
  infer_instance

theorem packedDepthKernel_apply (E : Environment) (t : ℝ) (ht : 0 ≤ t) (N : ℕ)
    (x : (i : Finset.Iic N) → State i.val) :
    packedDepthKernel E t ht N x =
      packedExtension E t ht N (x ⟨N, Finset.mem_Iic.mpr le_rfl⟩) := rfl

def packedDepthMeasure (E : Environment) (t : ℝ) (ht : 0 ≤ t) : Measure DepthTrajectory :=
  Kernel.trajMeasure (finitePackedMeasure E t ht 0) (packedDepthKernel E t ht)

instance packedDepthMeasure_isProbabilityMeasure (E : Environment) (t : ℝ) (ht : 0 ≤ t) :
    IsProbabilityMeasure (packedDepthMeasure E t ht) := by
  unfold packedDepthMeasure
  infer_instance

theorem packedExtension_comp (E : Environment) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    packedExtension E t ht N ∘ₘ finitePackedMeasure E t ht N =
      finitePackedMeasure E t ht (N + 1) := by
  have h := condDistrib_comp_map (μ := finitePackedMeasure E t ht (N + 1))
    (X := project N) (Y := id) (measurable_project N).aemeasurable aemeasurable_id
  rw [finitePackedMeasure_project N.le_succ, Measure.map_id] at h
  exact h

theorem packedDepthMeasure_succ (E : Environment) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    (packedDepthMeasure E t ht).map (fun x => x (N + 1)) =
      packedExtension E t ht N ∘ₘ
        (packedDepthMeasure E t ht).map (fun x => x N) := by
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (μ₀ := finitePackedMeasure E t ht 0) (κ := packedDepthKernel E t ht) (a := N)
  have hs := congrArg Measure.snd h
  rw [Measure.snd_compProd, Measure.snd_map_prodMk (by fun_prop) (by fun_prop)] at hs
  change packedDepthKernel E t ht N ∘ₘ
      (packedDepthMeasure E t ht).map (frestrictLe N) =
    (packedDepthMeasure E t ht).map (fun x => x (N + 1)) at hs
  rw [← hs]
  change ((packedDepthMeasure E t ht).map (frestrictLe N)).bind
      (fun x => packedExtension E t ht N (x ⟨N, Finset.mem_Iic.mpr le_rfl⟩)) =
    ((packedDepthMeasure E t ht).map (fun x => x N)).bind (packedExtension E t ht N)
  have hb := Measure.bind_map
    (m := (packedDepthMeasure E t ht).map (frestrictLe N))
    (f := fun x : (i : Finset.Iic N) → State i.val => x ⟨N, Finset.mem_Iic.mpr le_rfl⟩)
    (g := packedExtension E t ht N)
    (measurable_pi_apply _).aemeasurable (packedExtension E t ht N).aemeasurable
  rw [← hb, Measure.map_map (measurable_pi_apply _) (measurable_frestrictLe N)]
  rfl

theorem packedDepthMeasure_marginal (E : Environment) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    (packedDepthMeasure E t ht).map (fun x => x N) = finitePackedMeasure E t ht N := by
  induction N with
  | zero =>
    apply Measure.ext_of_singleton
    intro a
    have ha : ({a} : Set (State 0)) = Set.univ := by
      ext b
      simp [Subsingleton.elim b a]
    simp only [ha, measure_univ]
  | succ N ih => rw [packedDepthMeasure_succ, ih, packedExtension_comp]

theorem packedDepthMeasure_coherent_step (E : Environment) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    ∀ᵐ x ∂packedDepthMeasure E t ht, project N (x (N + 1)) = x N := by
  have hjoint : finitePackedMeasure E t ht N ⊗ₘ packedExtension E t ht N =
      (finitePackedMeasure E t ht (N + 1)).map (fun b => (project N b, b)) := by
    have h := compProd_map_condDistrib (μ := finitePackedMeasure E t ht (N + 1))
      (X := project N) (Y := id) (measurable_project N).aemeasurable aemeasurable_id
    rw [finitePackedMeasure_project N.le_succ] at h
    exact h
  have hext : ∀ᵐ z ∂finitePackedMeasure E t ht N ⊗ₘ packedExtension E t ht N,
      project N z.2 = z.1 := by
    rw [hjoint]
    apply (ae_map_iff (f := fun b : State (N + 1) => (project N b, b))
      (p := fun z : State N × State (N + 1) => project N z.2 = z.1)
      ((measurable_project N).prod measurable_id).aemeasurable
      (measurableSet_eq_fun ((measurable_project N).comp measurable_snd) measurable_fst)).2
    exact Filter.Eventually.of_forall (fun _ => rfl)
  have hcond := Measure.ae_ae_of_ae_compProd hext
  have hpref : ((packedDepthMeasure E t ht).map (frestrictLe N)).map
      (fun x : (i : Finset.Iic N) → State i.val =>
        x ⟨N, Finset.mem_Iic.mpr le_rfl⟩) = finitePackedMeasure E t ht N := by
    rw [Measure.map_map (measurable_pi_apply _) (measurable_frestrictLe N)]
    exact packedDepthMeasure_marginal E t ht N
  have hcond' : ∀ᵐ x ∂(packedDepthMeasure E t ht).map (frestrictLe N),
      ∀ᵐ y ∂packedDepthKernel E t ht N x, project N y = x ⟨N, Finset.mem_Iic.mpr le_rfl⟩ := by
    simp only [packedDepthKernel_apply]
    have hcondmap : ∀ᵐ a ∂((packedDepthMeasure E t ht).map (frestrictLe N)).map
        (fun x : (i : Finset.Iic N) → State i.val => x ⟨N, Finset.mem_Iic.mpr le_rfl⟩),
        ∀ᵐ y ∂packedExtension E t ht N a, project N y = a := by
      rw [hpref]
      exact hcond
    exact ae_of_ae_map
      (μ := (packedDepthMeasure E t ht).map (frestrictLe N))
      (p := fun a : State N => ∀ᵐ y ∂packedExtension E t ht N a, project N y = a)
      (f := fun x : (i : Finset.Iic N) → State i.val => x ⟨N, Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _).aemeasurable hcondmap
  have hprod := Measure.ae_compProd_of_ae_ae
    (p := fun z : ((i : Finset.Iic N) → State i.val) × State (N + 1) =>
      project N z.2 = z.1 ⟨N, Finset.mem_Iic.mpr le_rfl⟩)
    (measurableSet_eq_fun ((measurable_project N).comp measurable_snd)
      ((measurable_pi_apply _).comp measurable_fst)) hcond'
  rw [packedDepthMeasure,
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure] at hprod
  exact ae_of_ae_map (by fun_prop) hprod

theorem packedDepthMeasure_coherent (E : Environment) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ x ∂packedDepthMeasure E t ht, ∀ N : ℕ, project N (x (N + 1)) = x N := by
  rw [ae_all_iff]
  exact packedDepthMeasure_coherent_step E t ht

end DetStructures
