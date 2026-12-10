module

public import DetStructures.ArrayPath.Consistency
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! A countable depth trajectory of the consistent finite rational path laws.
Adapted from the already checked PackedLaw/Trajectory construction; the depth
coordinates now contain whole rational-time tracks, not single-time arrays. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal
namespace DetStructures.ArrayPath

abbrev TraceDepthTrajectory := (N : ℕ) → Trace N

def traceExtension (E : Environment) (ρ : (N : ℕ) → PMF (State N)) (N : ℕ) :
    Kernel (Trace N) (Trace (N + 1)) :=
  condDistrib id (traceProject N) (finiteTraceMeasure E (N + 1) (ρ (N + 1)))

instance traceExtension_isMarkovKernel (E : Environment) (ρ : (N : ℕ) → PMF (State N)) (N : ℕ) :
    IsMarkovKernel (traceExtension E ρ N) := by
  unfold traceExtension
  infer_instance

def traceDepthKernel (E : Environment) (ρ : (N : ℕ) → PMF (State N)) (N : ℕ) :
    Kernel ((i : Finset.Iic N) → Trace i.val) (Trace (N + 1)) :=
  (traceExtension E ρ N).comap (fun x => x ⟨N, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

instance traceDepthKernel_isMarkovKernel (E : Environment) (ρ : (N : ℕ) → PMF (State N)) (N : ℕ) :
    IsMarkovKernel (traceDepthKernel E ρ N) := by
  unfold traceDepthKernel
  infer_instance

theorem traceDepthKernel_apply (E : Environment) (ρ : (N : ℕ) → PMF (State N)) (N : ℕ)
    (x : (i : Finset.Iic N) → Trace i.val) :
    traceDepthKernel E ρ N x =
      traceExtension E ρ N (x ⟨N, Finset.mem_Iic.mpr le_rfl⟩) := rfl

def traceDepthMeasure (E : Environment) (ρ : (N : ℕ) → PMF (State N)) : Measure TraceDepthTrajectory :=
  Kernel.trajMeasure (finiteTraceMeasure E 0 (ρ 0)) (traceDepthKernel E ρ)

instance traceDepthMeasure_isProbabilityMeasure (E : Environment) (ρ : (N : ℕ) → PMF (State N)) :
    IsProbabilityMeasure (traceDepthMeasure E ρ) := by
  unfold traceDepthMeasure
  infer_instance

theorem traceExtension_comp (E : Environment) (ρ : (N : ℕ) → PMF (State N))
    (hρ : InitialConsistent ρ) (N : ℕ) :
    traceExtension E ρ N ∘ₘ finiteTraceMeasure E N (ρ N) =
      finiteTraceMeasure E (N + 1) (ρ (N + 1)) := by
  have h := condDistrib_comp_map (μ := finiteTraceMeasure E (N + 1) (ρ (N + 1)))
    (X := traceProject N) (Y := id) (measurable_traceProject N).aemeasurable aemeasurable_id
  rw [finiteTraceMeasure_succ E ρ hρ N, Measure.map_id] at h
  exact h

theorem traceDepthMeasure_succ (E : Environment) (ρ : (N : ℕ) → PMF (State N)) (N : ℕ) :
    (traceDepthMeasure E ρ).map (fun x => x (N + 1)) =
      traceExtension E ρ N ∘ₘ
        (traceDepthMeasure E ρ).map (fun x => x N) := by
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (μ₀ := finiteTraceMeasure E 0 (ρ 0)) (κ := traceDepthKernel E ρ) (a := N)
  have hs := congrArg Measure.snd h
  rw [Measure.snd_compProd, Measure.snd_map_prodMk (by fun_prop) (by fun_prop)] at hs
  change traceDepthKernel E ρ N ∘ₘ
      (traceDepthMeasure E ρ).map (frestrictLe N) =
    (traceDepthMeasure E ρ).map (fun x => x (N + 1)) at hs
  rw [← hs]
  change ((traceDepthMeasure E ρ).map (frestrictLe N)).bind
      (fun x => traceExtension E ρ N (x ⟨N, Finset.mem_Iic.mpr le_rfl⟩)) =
    ((traceDepthMeasure E ρ).map (fun x => x N)).bind (traceExtension E ρ N)
  have hb := Measure.bind_map
    (m := (traceDepthMeasure E ρ).map (frestrictLe N))
    (f := fun x : (i : Finset.Iic N) → Trace i.val => x ⟨N, Finset.mem_Iic.mpr le_rfl⟩)
    (g := traceExtension E ρ N)
    (measurable_pi_apply _).aemeasurable (traceExtension E ρ N).aemeasurable
  rw [← hb, Measure.map_map (measurable_pi_apply _) (measurable_frestrictLe N)]
  rfl

theorem traceDepthMeasure_marginal (E : Environment) (ρ : (N : ℕ) → PMF (State N))
    (hρ : InitialConsistent ρ) (N : ℕ) :
    (traceDepthMeasure E ρ).map (fun x => x N) = finiteTraceMeasure E N (ρ N) := by
  induction N with
  | zero =>
    apply Measure.ext_of_singleton
    intro a
    have ha : ({a} : Set (Trace 0)) = Set.univ := by
      ext b
      simp [Subsingleton.elim b a]
    simp only [ha, measure_univ]
  | succ N ih => rw [traceDepthMeasure_succ, ih, traceExtension_comp E ρ hρ]

theorem traceDepthMeasure_coherent_step (E : Environment) (ρ : (N : ℕ) → PMF (State N))
    (hρ : InitialConsistent ρ) (N : ℕ) :
    ∀ᵐ x ∂traceDepthMeasure E ρ, traceProject N (x (N + 1)) = x N := by
  have hjoint : finiteTraceMeasure E N (ρ N) ⊗ₘ traceExtension E ρ N =
      (finiteTraceMeasure E (N + 1) (ρ (N + 1))).map (fun b => (traceProject N b, b)) := by
    have h := compProd_map_condDistrib (μ := finiteTraceMeasure E (N + 1) (ρ (N + 1)))
      (X := traceProject N) (Y := id) (measurable_traceProject N).aemeasurable aemeasurable_id
    rw [finiteTraceMeasure_succ E ρ hρ N] at h
    exact h
  have hext : ∀ᵐ z ∂finiteTraceMeasure E N (ρ N) ⊗ₘ traceExtension E ρ N,
      traceProject N z.2 = z.1 := by
    rw [hjoint]
    apply (ae_map_iff (f := fun b : Trace (N + 1) => (traceProject N b, b))
      (p := fun z : Trace N × Trace (N + 1) => traceProject N z.2 = z.1)
      ((measurable_traceProject N).prod measurable_id).aemeasurable
      (measurableSet_eq_fun ((measurable_traceProject N).comp measurable_snd) measurable_fst)).2
    exact Filter.Eventually.of_forall (fun _ => rfl)
  have hcond := Measure.ae_ae_of_ae_compProd hext
  have hpref : ((traceDepthMeasure E ρ).map (frestrictLe N)).map
      (fun x : (i : Finset.Iic N) → Trace i.val =>
        x ⟨N, Finset.mem_Iic.mpr le_rfl⟩) = finiteTraceMeasure E N (ρ N) := by
    rw [Measure.map_map (measurable_pi_apply _) (measurable_frestrictLe N)]
    exact traceDepthMeasure_marginal E ρ hρ N
  have hcond' : ∀ᵐ x ∂(traceDepthMeasure E ρ).map (frestrictLe N),
      ∀ᵐ y ∂traceDepthKernel E ρ N x, traceProject N y = x ⟨N, Finset.mem_Iic.mpr le_rfl⟩ := by
    simp only [traceDepthKernel_apply]
    have hcondmap : ∀ᵐ a ∂((traceDepthMeasure E ρ).map (frestrictLe N)).map
        (fun x : (i : Finset.Iic N) → Trace i.val => x ⟨N, Finset.mem_Iic.mpr le_rfl⟩),
        ∀ᵐ y ∂traceExtension E ρ N a, traceProject N y = a := by
      rw [hpref]
      exact hcond
    exact ae_of_ae_map
      (μ := (traceDepthMeasure E ρ).map (frestrictLe N))
      (p := fun a : Trace N => ∀ᵐ y ∂traceExtension E ρ N a, traceProject N y = a)
      (f := fun x : (i : Finset.Iic N) → Trace i.val => x ⟨N, Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _).aemeasurable hcondmap
  have hprod := Measure.ae_compProd_of_ae_ae
    (p := fun z : ((i : Finset.Iic N) → Trace i.val) × Trace (N + 1) =>
      traceProject N z.2 = z.1 ⟨N, Finset.mem_Iic.mpr le_rfl⟩)
    (measurableSet_eq_fun ((measurable_traceProject N).comp measurable_snd)
      ((measurable_pi_apply _).comp measurable_fst)) hcond'
  rw [traceDepthMeasure,
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure] at hprod
  exact ae_of_ae_map (by fun_prop) hprod

theorem traceDepthMeasure_coherent (E : Environment) (ρ : (N : ℕ) → PMF (State N))
    (hρ : InitialConsistent ρ) :
    ∀ᵐ x ∂traceDepthMeasure E ρ, ∀ N : ℕ, traceProject N (x (N + 1)) = x N := by
  rw [ae_all_iff]
  exact traceDepthMeasure_coherent_step E ρ hρ

end DetStructures.ArrayPath
