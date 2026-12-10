module

public import KM.Graphical.BlockRawFiniteLaw
public import KM.NaturalDoobSegments
public import Mathlib.Probability.Kernel.CondDistrib

/-! A projective extension of the raw finite-time probabilities along any
countable sequence of physical times. Successive finite grids are coupled
by their actual conditional distributions, then read on a common trace. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
open MeasureTheory ProbabilityTheory Preorder Filter
open scoped ENNReal NNReal
namespace KM.Graphical.BlockRawTrace
open BlockRawFiniteLaw

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The first `N+1` physical times, with repetitions removed. -/
def grid (e : ℕ → ℝ≥0) (N : ℕ) : Finset ℝ≥0 := (Finset.range (N+1)).image e

theorem grid_mono (e : ℕ → ℝ≥0) : Monotone (grid e) := by
  intro M N h
  exact Finset.image_mono e (Finset.range_mono (Nat.succ_le_succ h))

theorem mem_grid (e : ℕ → ℝ≥0) (i N : ℕ) (h : i ≤ N) : e i ∈ grid e N :=
  Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩

abbrev GridState (e : ℕ → ℝ≥0) (N : ℕ) := grid e N → α
abbrev Tower (e : ℕ → ℝ≥0) := (N : ℕ) → GridState (α := α) e N

def project (e : ℕ → ℝ≥0) (M N : ℕ) (hMN : M ≤ N)
    (z : GridState (α := α) e N) : GridState (α := α) e M :=
  Finset.restrict₂ (π := fun _ : ℝ≥0 => α) (grid_mono e hMN) z

theorem project_measurable (e : ℕ → ℝ≥0) (M N : ℕ) (hMN : M ≤ N) :
    Measurable (project (α := α) e M N hMN) := by
  exact Measurable.of_eval fun _ => measurable_pi_apply _

def gridLaw (P : ℝ≥0 → α → PMF α) (x : α) (e : ℕ → ℝ≥0) (N : ℕ) :
    Measure (GridState (α := α) e N) := (finitePMF P x (grid e N)).toMeasure

instance gridLaw_probability (P : ℝ≥0 → α → PMF α) (x : α) (e : ℕ → ℝ≥0) (N : ℕ) :
    IsProbabilityMeasure (gridLaw P x e N) := by unfold gridLaw; infer_instance

theorem gridLaw_project (P : ℝ≥0 → α → PMF α)
    (hcomp : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (x : α) (e : ℕ → ℝ≥0) (M N : ℕ) (hMN : M ≤ N) :
    (gridLaw P x e N).map (project e M N hMN) = gridLaw P x e M := by
  rw [gridLaw, PMF.toMeasure_map _ _ (project_measurable e M N hMN)]
  exact congrArg PMF.toMeasure (finitePMF_projective P hcomp x _ _ (grid_mono e hMN))

section Extension
variable [Nonempty α]

private instance gridState_standardBorel (e : ℕ → ℝ≥0) (N : ℕ) :
    StandardBorelSpace (GridState (α := α) e N) := by infer_instance

def extension (P : ℝ≥0 → α → PMF α) (x : α) (e : ℕ → ℝ≥0) (N : ℕ) :
    Kernel (GridState (α := α) e N) (GridState (α := α) e (N+1)) :=
  condDistrib id (project e N (N+1) (Nat.le_succ N)) (gridLaw P x e (N+1))

instance extension_markov (P : ℝ≥0 → α → PMF α) (x : α) (e : ℕ → ℝ≥0) (N : ℕ) :
    IsMarkovKernel (extension P x e N) := by unfold extension; infer_instance

def towerKernel (P : ℝ≥0 → α → PMF α) (x : α) (e : ℕ → ℝ≥0) (N : ℕ) :
    Kernel ((i : Finset.Iic N) → GridState (α := α) e i.val) (GridState (α := α) e (N+1)) :=
  (extension P x e N).comap (fun z => z ⟨N, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

instance towerKernel_markov (P : ℝ≥0 → α → PMF α) (x : α) (e : ℕ → ℝ≥0) (N : ℕ) :
    IsMarkovKernel (towerKernel P x e N) := by unfold towerKernel; infer_instance

def towerLaw (P : ℝ≥0 → α → PMF α) (x : α) (e : ℕ → ℝ≥0) :
    Measure (Tower (α := α) e) := Kernel.trajMeasure (gridLaw P x e 0) (towerKernel P x e)

instance towerLaw_probability (P : ℝ≥0 → α → PMF α) (x : α) (e : ℕ → ℝ≥0) :
    IsProbabilityMeasure (towerLaw P x e) := by unfold towerLaw; infer_instance

theorem extension_comp (P : ℝ≥0 → α → PMF α)
    (hcomp : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (x : α) (e : ℕ → ℝ≥0) (N : ℕ) :
    extension P x e N ∘ₘ gridLaw P x e N = gridLaw P x e (N+1) := by
  have h := condDistrib_comp_map (μ := gridLaw P x e (N+1))
    (X := project e N (N+1) (Nat.le_succ N)) (Y := id)
    (project_measurable e N (N+1) (Nat.le_succ N)).aemeasurable aemeasurable_id
  rw [gridLaw_project P hcomp x e N (N+1) (Nat.le_succ N), Measure.map_id] at h
  exact h

theorem towerLaw_succ (P : ℝ≥0 → α → PMF α) (x : α) (e : ℕ → ℝ≥0) (N : ℕ) :
    (towerLaw P x e).map (fun z => z (N+1)) =
      extension P x e N ∘ₘ (towerLaw P x e).map (fun z => z N) := by
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (μ₀ := gridLaw P x e 0) (κ := towerKernel P x e) (a := N)
  have hs := congrArg Measure.snd h
  rw [Measure.snd_compProd, Measure.snd_map_prodMk (by fun_prop) (by fun_prop)] at hs
  change towerKernel P x e N ∘ₘ (towerLaw P x e).map (frestrictLe N) =
    (towerLaw P x e).map (fun z => z (N+1)) at hs
  rw [← hs]
  change ((towerLaw P x e).map (frestrictLe N)).bind
      (fun z => extension P x e N (z ⟨N, Finset.mem_Iic.mpr le_rfl⟩)) =
    ((towerLaw P x e).map (fun z => z N)).bind (extension P x e N)
  have hb := Measure.bind_map (m := (towerLaw P x e).map (frestrictLe N))
    (f := fun z : (i : Finset.Iic N) → GridState (α := α) e i.val =>
      z ⟨N, Finset.mem_Iic.mpr le_rfl⟩) (g := extension P x e N)
    (measurable_pi_apply _).aemeasurable (extension P x e N).aemeasurable
  rw [← hb, Measure.map_map (measurable_pi_apply _) (measurable_frestrictLe N)]
  rfl

theorem towerLaw_marginal (P : ℝ≥0 → α → PMF α)
    (hcomp : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (x : α) (e : ℕ → ℝ≥0) (N : ℕ) :
    (towerLaw P x e).map (fun z => z N) = gridLaw P x e N := by
  induction N with
  | zero => exact NaturalDoobSegments.trajMeasure_map_zero _ _
  | succ N ih => rw [towerLaw_succ, ih, extension_comp P hcomp]

theorem towerLaw_coherent_step (P : ℝ≥0 → α → PMF α)
    (hcomp : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (x : α) (e : ℕ → ℝ≥0) (N : ℕ) :
    ∀ᵐ z ∂towerLaw P x e, project e N (N+1) (Nat.le_succ N) (z (N+1)) = z N := by
  have hjoint : gridLaw P x e N ⊗ₘ extension P x e N =
      (gridLaw P x e (N+1)).map (fun b => (project e N (N+1) (Nat.le_succ N) b, b)) := by
    have h := compProd_map_condDistrib (μ := gridLaw P x e (N+1))
      (X := project e N (N+1) (Nat.le_succ N)) (Y := id)
      (project_measurable e N (N+1) (Nat.le_succ N)).aemeasurable aemeasurable_id
    rw [gridLaw_project P hcomp x e N (N+1) (Nat.le_succ N)] at h
    exact h
  have hext : ∀ᵐ z ∂gridLaw P x e N ⊗ₘ extension P x e N,
      project e N (N+1) (Nat.le_succ N) z.2 = z.1 := by
    rw [hjoint]
    apply (ae_map_iff (f := fun b : GridState (α := α) e (N+1) =>
      (project e N (N+1) (Nat.le_succ N) b, b))
      (p := fun z : GridState (α := α) e N × GridState (α := α) e (N+1) =>
        project e N (N+1) (Nat.le_succ N) z.2 = z.1)
      ((project_measurable e N (N+1) (Nat.le_succ N)).prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun ((project_measurable e N (N+1) (Nat.le_succ N)).comp measurable_snd)
        measurable_fst)).2
    exact ae_of_all _ fun _ => rfl
  have hcond := Measure.ae_ae_of_ae_compProd hext
  have hpref : ((towerLaw P x e).map (frestrictLe N)).map
      (fun z : (i : Finset.Iic N) → GridState (α := α) e i.val =>
        z ⟨N, Finset.mem_Iic.mpr le_rfl⟩) = gridLaw P x e N := by
    rw [Measure.map_map (measurable_pi_apply _) (measurable_frestrictLe N)]
    exact towerLaw_marginal P hcomp x e N
  have hcond' : ∀ᵐ z ∂(towerLaw P x e).map (frestrictLe N),
      ∀ᵐ y ∂towerKernel P x e N z,
        project e N (N+1) (Nat.le_succ N) y = z ⟨N, Finset.mem_Iic.mpr le_rfl⟩ := by
    change ∀ᵐ z ∂(towerLaw P x e).map (frestrictLe N),
      ∀ᵐ y ∂extension P x e N (z ⟨N, Finset.mem_Iic.mpr le_rfl⟩), _
    have hmap : ∀ᵐ a ∂((towerLaw P x e).map (frestrictLe N)).map
        (fun z : (i : Finset.Iic N) → GridState (α := α) e i.val =>
          z ⟨N, Finset.mem_Iic.mpr le_rfl⟩),
        ∀ᵐ y ∂extension P x e N a, project e N (N+1) (Nat.le_succ N) y = a := by
      rw [hpref]
      exact hcond
    exact ae_of_ae_map (measurable_pi_apply _).aemeasurable hmap
  have hprod := Measure.ae_compProd_of_ae_ae
    (p := fun z : ((i : Finset.Iic N) → GridState (α := α) e i.val) × GridState (α := α) e (N+1) =>
      project e N (N+1) (Nat.le_succ N) z.2 = z.1 ⟨N, Finset.mem_Iic.mpr le_rfl⟩)
    (measurableSet_eq_fun ((project_measurable e N (N+1) (Nat.le_succ N)).comp measurable_snd)
      ((measurable_pi_apply _).comp measurable_fst)) hcond'
  rw [towerLaw, Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure] at hprod
  exact ae_of_ae_map (by fun_prop) hprod

theorem towerLaw_coherent (P : ℝ≥0 → α → PMF α)
    (hcomp : ∀ s t x, (P s x).bind (P t) = P (s+t) x) (x : α) (e : ℕ → ℝ≥0) :
    ∀ᵐ z ∂towerLaw P x e, ∀ N, project e N (N+1) (Nat.le_succ N) (z (N+1)) = z N :=
  ae_all_iff.mpr (towerLaw_coherent_step P hcomp x e)

theorem coherent_restrict (e : ℕ → ℝ≥0) (z : Tower (α := α) e)
    (hz : ∀ N, project e N (N+1) (Nat.le_succ N) (z (N+1)) = z N)
    (M N : ℕ) (hMN : M ≤ N) : project e M N hMN (z N) = z M := by
  induction N, hMN using Nat.le_induction with
  | base => rfl
  | succ N hMN ih =>
    calc
      _ = project e M N hMN (project e N (N+1) (Nat.le_succ N) (z (N+1))) := rfl
      _ = _ := by rw [hz N, ih]

/-- Read the nth physical time from the first grid containing it. -/
def trace (e : ℕ → ℝ≥0) (z : Tower (α := α) e) (n : ℕ) : α :=
  z n ⟨e n, mem_grid e n n le_rfl⟩

theorem trace_measurable (e : ℕ → ℝ≥0) : Measurable (trace (α := α) e) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).comp (measurable_pi_apply _)

def traceLaw (P : ℝ≥0 → α → PMF α) (x : α) (e : ℕ → ℝ≥0) : Measure (ℕ → α) :=
  (towerLaw P x e).map (trace e)

instance traceLaw_probability (P : ℝ≥0 → α → PMF α) (x : α) (e : ℕ → ℝ≥0) :
    IsProbabilityMeasure (traceLaw P x e) := by unfold traceLaw; infer_instance

theorem traceLaw_finite (P : ℝ≥0 → α → PMF α)
    (hcomp : ∀ s t x, (P s x).bind (P t) = P (s+t) x)
    (x : α) (e : ℕ → ℝ≥0) (I : Finset ℕ) (N : ℕ) (hN : ∀ i ∈ I, i ≤ N) :
    (traceLaw P x e).map I.restrict =
      (gridLaw P x e N).map (fun z i => z ⟨e i.val, mem_grid e i.val N (hN i.val i.property)⟩) := by
  rw [traceLaw, Measure.map_map (show Measurable I.restrict from
    Measurable.of_eval fun i => measurable_pi_apply i.val) (trace_measurable e),
    ← towerLaw_marginal P hcomp x e N,
    Measure.map_map (show Measurable (fun z : GridState (α := α) e N =>
      fun i : I => z ⟨e i.val, mem_grid e i.val N (hN i.val i.property)⟩) from by fun_prop)
      (measurable_pi_apply N)]
  apply Measure.map_congr
  filter_upwards [towerLaw_coherent P hcomp x e] with z hz
  funext i
  exact (congrFun (coherent_restrict e z hz i.val N (hN i.val i.property))
    ⟨e i.val, mem_grid e i.val i.val le_rfl⟩).symm
end Extension
end KM.Graphical.BlockRawTrace
