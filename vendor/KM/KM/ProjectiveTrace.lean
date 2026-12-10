module

public import KM.BoundedAlternating
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

                                                                             
                                                               
                                                                         
                                                         
                                                 
                                                         
                                                                      

                                                                    
                                                                           
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal
namespace KM.ProjectiveTrace

abbrev Trace (d : ℕ) := ℚ → KM.State d

/-- Literal restriction, with the existing zero extension when M exceeds N. -/
def projectState (M : ℕ) {N : ℕ} (a : KM.State N) : KM.State M :=
  fun l i => KM.entry a l.val i.val

@[simp] theorem projectState_self {N : ℕ} (a : KM.State N) : projectState N a = a := by
  funext l i
  simp [projectState, KM.entry]

theorem entry_projectState (M : ℕ) {N : ℕ} (a : KM.State N)
    (l i : ℕ) (hl : l < M) (hi : i < M) :
    KM.entry (projectState M a) l i = KM.entry a l i := by
  simp [KM.entry, projectState, hl, hi]

/-- Restriction through any larger depth agrees with direct restriction. -/
theorem projectState_project (M N : ℕ) {P : ℕ} (a : KM.State P) (hMN : M ≤ N) :
    projectState M (projectState N a) = projectState M a := by
  funext l i
  exact entry_projectState N a l.val i.val (by omega) (by omega)

/-- Projection of whole rational-time traces by one depth. -/
def traceProject (d : ℕ) (a : Trace (d + 1)) : Trace d :=
  fun q => projectState d (a q)

theorem measurable_projectState (M N : ℕ) :
    Measurable (projectState M : KM.State N → KM.State M) :=
  measurable_of_countable _

theorem measurable_traceProject (d : ℕ) : Measurable (traceProject d) := by
  unfold traceProject
  fun_prop

@[simp] theorem traceProject_apply (d : ℕ) (a : Trace (d + 1)) (q : ℚ) :
    traceProject d a q = projectState d (a q) := rfl

instance (d : ℕ) : StandardBorelSpace (Trace d) := by infer_instance

/-- A family is consistent when its adjacent whole-trace laws project exactly. -/
def Consistent (μ : (d : ℕ) → Measure (Trace d)) : Prop :=
  ∀ d, (μ (d + 1)).map (traceProject d) = μ d

abbrev TraceDepthTrajectory := (d : ℕ) → Trace d

def traceExtension (μ : (N : ℕ) → Measure (Trace N)) [∀ N, IsProbabilityMeasure (μ N)] (N : ℕ) :
    Kernel (Trace N) (Trace (N + 1)) :=
  condDistrib id (traceProject N) (μ (N + 1))

instance traceExtension_isMarkovKernel (μ : (N : ℕ) → Measure (Trace N)) [∀ N, IsProbabilityMeasure (μ N)] (N : ℕ) :
    IsMarkovKernel (traceExtension μ N) := by
  unfold traceExtension
  infer_instance

def traceDepthKernel (μ : (N : ℕ) → Measure (Trace N)) [∀ N, IsProbabilityMeasure (μ N)] (N : ℕ) :
    Kernel ((i : Finset.Iic N) → Trace i.val) (Trace (N + 1)) :=
  (traceExtension μ N).comap (fun x => x ⟨N, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

instance traceDepthKernel_isMarkovKernel (μ : (N : ℕ) → Measure (Trace N)) [∀ N, IsProbabilityMeasure (μ N)] (N : ℕ) :
    IsMarkovKernel (traceDepthKernel μ N) := by
  unfold traceDepthKernel
  infer_instance

theorem traceDepthKernel_apply (μ : (N : ℕ) → Measure (Trace N)) [∀ N, IsProbabilityMeasure (μ N)] (N : ℕ)
    (x : (i : Finset.Iic N) → Trace i.val) :
    traceDepthKernel μ N x =
      traceExtension μ N (x ⟨N, Finset.mem_Iic.mpr le_rfl⟩) := rfl

def traceDepthMeasure (μ : (N : ℕ) → Measure (Trace N)) [∀ N, IsProbabilityMeasure (μ N)] : Measure TraceDepthTrajectory :=
  Kernel.trajMeasure (μ 0) (traceDepthKernel μ)

instance traceDepthMeasure_isProbabilityMeasure (μ : (N : ℕ) → Measure (Trace N)) [∀ N, IsProbabilityMeasure (μ N)] :
    IsProbabilityMeasure (traceDepthMeasure μ) := by
  unfold traceDepthMeasure
  infer_instance

theorem traceExtension_comp (μ : (N : ℕ) → Measure (Trace N)) [∀ N, IsProbabilityMeasure (μ N)]
    (hμ : Consistent μ) (N : ℕ) :
    traceExtension μ N ∘ₘ μ N =
      μ (N + 1) := by
  have h := condDistrib_comp_map (μ := μ (N + 1))
    (X := traceProject N) (Y := id) (measurable_traceProject N).aemeasurable aemeasurable_id
  rw [hμ N, Measure.map_id] at h
  exact h

theorem traceDepthMeasure_succ (μ : (N : ℕ) → Measure (Trace N)) [∀ N, IsProbabilityMeasure (μ N)] (N : ℕ) :
    (traceDepthMeasure μ).map (fun x => x (N + 1)) =
      traceExtension μ N ∘ₘ
        (traceDepthMeasure μ).map (fun x => x N) := by
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (μ₀ := μ 0) (κ := traceDepthKernel μ) (a := N)
  have hs := congrArg Measure.snd h
  rw [Measure.snd_compProd, Measure.snd_map_prodMk (by fun_prop) (by fun_prop)] at hs
  change traceDepthKernel μ N ∘ₘ
      (traceDepthMeasure μ).map (frestrictLe N) =
    (traceDepthMeasure μ).map (fun x => x (N + 1)) at hs
  rw [← hs]
  change ((traceDepthMeasure μ).map (frestrictLe N)).bind
      (fun x => traceExtension μ N (x ⟨N, Finset.mem_Iic.mpr le_rfl⟩)) =
    ((traceDepthMeasure μ).map (fun x => x N)).bind (traceExtension μ N)
  have hb := Measure.bind_map
    (m := (traceDepthMeasure μ).map (frestrictLe N))
    (f := fun x : (i : Finset.Iic N) → Trace i.val => x ⟨N, Finset.mem_Iic.mpr le_rfl⟩)
    (g := traceExtension μ N)
    (measurable_pi_apply _).aemeasurable (traceExtension μ N).aemeasurable
  rw [← hb, Measure.map_map (measurable_pi_apply _) (measurable_frestrictLe N)]
  rfl

theorem traceDepthMeasure_marginal (μ : (N : ℕ) → Measure (Trace N)) [∀ N, IsProbabilityMeasure (μ N)]
    (hμ : Consistent μ) (N : ℕ) :
    (traceDepthMeasure μ).map (fun x => x N) = μ N := by
  induction N with
  | zero =>
    apply Measure.ext_of_singleton
    intro a
    have ha : ({a} : Set (Trace 0)) = Set.univ := by
      ext b
      simp [Subsingleton.elim b a]
    simp only [ha, measure_univ]
  | succ N ih => rw [traceDepthMeasure_succ, ih, traceExtension_comp μ hμ]

theorem traceDepthMeasure_coherent_step (μ : (N : ℕ) → Measure (Trace N)) [∀ N, IsProbabilityMeasure (μ N)]
    (hμ : Consistent μ) (N : ℕ) :
    ∀ᵐ x ∂traceDepthMeasure μ, traceProject N (x (N + 1)) = x N := by
  have hjoint : μ N ⊗ₘ traceExtension μ N =
      (μ (N + 1)).map (fun b => (traceProject N b, b)) := by
    have h := compProd_map_condDistrib (μ := μ (N + 1))
      (X := traceProject N) (Y := id) (measurable_traceProject N).aemeasurable aemeasurable_id
    rw [hμ N] at h
    exact h
  have hext : ∀ᵐ z ∂μ N ⊗ₘ traceExtension μ N,
      traceProject N z.2 = z.1 := by
    rw [hjoint]
    apply (ae_map_iff (f := fun b : Trace (N + 1) => (traceProject N b, b))
      (p := fun z : Trace N × Trace (N + 1) => traceProject N z.2 = z.1)
      ((measurable_traceProject N).prod measurable_id).aemeasurable
      (measurableSet_eq_fun ((measurable_traceProject N).comp measurable_snd) measurable_fst)).2
    exact Filter.Eventually.of_forall (fun _ => rfl)
  have hcond := Measure.ae_ae_of_ae_compProd hext
  have hpref : ((traceDepthMeasure μ).map (frestrictLe N)).map
      (fun x : (i : Finset.Iic N) → Trace i.val =>
        x ⟨N, Finset.mem_Iic.mpr le_rfl⟩) = μ N := by
    rw [Measure.map_map (measurable_pi_apply _) (measurable_frestrictLe N)]
    exact traceDepthMeasure_marginal μ hμ N
  have hcond' : ∀ᵐ x ∂(traceDepthMeasure μ).map (frestrictLe N),
      ∀ᵐ y ∂traceDepthKernel μ N x, traceProject N y = x ⟨N, Finset.mem_Iic.mpr le_rfl⟩ := by
    simp only [traceDepthKernel_apply]
    have hcondmap : ∀ᵐ a ∂((traceDepthMeasure μ).map (frestrictLe N)).map
        (fun x : (i : Finset.Iic N) → Trace i.val => x ⟨N, Finset.mem_Iic.mpr le_rfl⟩),
        ∀ᵐ y ∂traceExtension μ N a, traceProject N y = a := by
      rw [hpref]
      exact hcond
    exact ae_of_ae_map
      (μ := (traceDepthMeasure μ).map (frestrictLe N))
      (p := fun a : Trace N => ∀ᵐ y ∂traceExtension μ N a, traceProject N y = a)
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

theorem traceDepthMeasure_coherent (μ : (N : ℕ) → Measure (Trace N)) [∀ N, IsProbabilityMeasure (μ N)]
    (hμ : Consistent μ) :
    ∀ᵐ x ∂traceDepthMeasure μ, ∀ N : ℕ, traceProject N (x (N + 1)) = x N := by
  rw [ae_all_iff]
  exact traceDepthMeasure_coherent_step μ hμ



/-- Deterministic adjacent coherence gives every finite restriction. -/
theorem restriction_of_coherent (x : TraceDepthTrajectory)
    (hx : ∀ d, traceProject d (x (d + 1)) = x d)
    (M N : ℕ) (hMN : M ≤ N) (q : ℚ) :
    projectState M (x N q) = x M q := by
  induction N, hMN using Nat.le_induction with
  | base => exact projectState_self _
  | succ N hMN ih =>
    have hc : projectState N (x (N + 1) q) = x N q := congrFun (hx N) q
    calc
      _ = projectState M (projectState N (x (N + 1) q)) :=
        (projectState_project M N _ hMN).symm
      _ = projectState M (x N q) := congrArg (projectState M) hc
      _ = _ := ih

/-- One event gives all depth restrictions, rational times, and coordinates. -/
theorem traceDepthMeasure_restrictions (μ : (N : ℕ) → Measure (Trace N))
    [∀ N, IsProbabilityMeasure (μ N)] (hμ : Consistent μ) :
    ∀ᵐ x ∂traceDepthMeasure μ, ∀ M N : ℕ, M ≤ N → ∀ q : ℚ,
      projectState M (x N q) = x M q := by
  filter_upwards [traceDepthMeasure_coherent μ hμ] with x hx
  exact restriction_of_coherent x hx


/-- Glue a depth tower into a rational-time infinite array. Each cell is read
from the first depth containing both of its indices. -/
def infiniteTrace (x : TraceDepthTrajectory) : ℚ → KM.InfiniteState :=
  fun q l i => KM.entry (x (max l i + 1) q) l i

theorem measurable_infiniteTrace : Measurable infiniteTrace := by
  apply Measurable.of_eval
  intro q
  apply Measurable.of_eval
  intro l
  apply Measurable.of_eval
  intro i
  have hl : l < max l i + 1 := by omega
  have hi : i < max l i + 1 := by omega
  simp only [infiniteTrace, KM.entry, dite_eq_left hl, dite_eq_left hi]
  exact (measurable_of_countable (fun a : KM.State (max l i + 1) =>
    a ⟨l, hl⟩ ⟨i, hi⟩)).comp
      ((measurable_pi_apply q).comp (measurable_pi_apply (max l i + 1)))

/-- A coherent tower is recovered at every finite depth after gluing. -/
theorem restrictArray_infiniteTrace (x : TraceDepthTrajectory)
    (hx : ∀ N, traceProject N (x (N + 1)) = x N) (d : ℕ) (q : ℚ) :
    KM.restrictArray d (infiniteTrace x q) = x d q := by
  funext l i
  let D := max l.val i.val + 1
  have hl : l.val < D := by dsimp [D]; omega
  have hi : i.val < D := by dsimp [D]; omega
  have hD : D ≤ d := by dsimp [D]; omega
  have hr := restriction_of_coherent x hx D d hD q
  change KM.entry (x D q) l.val i.val = x d q l i
  calc
    _ = KM.entry (projectState D (x d q)) l.val i.val := congrArg
      (fun a : KM.State D => KM.entry a l.val i.val) hr.symm
    _ = KM.entry (x d q) l.val i.val := entry_projectState D _ _ _ hl hi
    _ = _ := by simp [KM.entry]

/-- Gluing preserves every finite trace on one probability-one event. -/
theorem traceDepthMeasure_gluing (μ : (N : ℕ) → Measure (Trace N))
    [∀ N, IsProbabilityMeasure (μ N)] (hμ : Consistent μ) :
    ∀ᵐ x ∂traceDepthMeasure μ, ∀ d : ℕ, ∀ q : ℚ,
      KM.restrictArray d (infiniteTrace x q) = x d q := by
  filter_upwards [traceDepthMeasure_coherent μ hμ] with x hx
  exact restrictArray_infiniteTrace x hx


/-- The glued rational array has exactly the prescribed whole finite trace law. -/
theorem traceDepthMeasure_glued_marginal (μ : (N : ℕ) → Measure (Trace N))
    [∀ N, IsProbabilityMeasure (μ N)] (hμ : Consistent μ) (d : ℕ) :
    (traceDepthMeasure μ).map (fun x q => KM.restrictArray d (infiniteTrace x q)) = μ d := by
  calc
    _ = (traceDepthMeasure μ).map (fun x => x d) := by
      apply Measure.map_congr
      filter_upwards [traceDepthMeasure_gluing μ hμ] with x hx
      exact funext (hx d)
    _ = _ := traceDepthMeasure_marginal μ hμ d

/-- A probability law of glued whole rational-time infinite arrays. -/
def infiniteTraceMeasure (μ : (N : ℕ) → Measure (Trace N))
    [∀ N, IsProbabilityMeasure (μ N)] : Measure (ℚ → KM.InfiniteState) :=
  (traceDepthMeasure μ).map infiniteTrace

instance infiniteTraceMeasure_isProbabilityMeasure (μ : (N : ℕ) → Measure (Trace N))
    [∀ N, IsProbabilityMeasure (μ N)] : IsProbabilityMeasure (infiniteTraceMeasure μ) := by
  unfold infiniteTraceMeasure
  infer_instance

end KM.ProjectiveTrace
