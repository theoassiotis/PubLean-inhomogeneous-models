module

public import DetStructures.Path.IndependentTransitions
public import DetStructures.MarkovFunctions
public import Mathlib.Probability.Independence.Process.Basic
public import Mathlib.Data.Finset.Sort

/-! Actual independence of coordinate processes follows from their full joint
Markov finite-dimensional laws. The main application must supply these laws
for the constructed process; no realization or independence is assumed here. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace DetStructures.Path

variable {Ω : Type*} [MeasurableSpace Ω]

@[simp] theorem fdd_delta {α : Type*} (P : ℝ → α → α → ℝ) (x : α)
    {m : ℕ} (times : Fin (m+1) → ℝ) (states : Fin (m+1) → α) :
    fdd P (delta x) times states = P (times 0) x (states 0) *
      ∏ j : Fin m, P (times j.succ - times j.castSucc) (states j.castSucc) (states j.succ) := by
  simp [fdd, delta]

theorem scan_fdd_factorization (E : Environment) {N m : ℕ}
    (x : Row N) (times : Fin (m+1) → ℝ) (states : Fin (m+1) → Row N) :
    fdd (fun t => poissonEvolution (KM.jointClock E N) (KM.scanStep E) t)
      (delta x) times states =
      ∏ i, fdd (birth E) (delta (x i)) times (fun j => states j i) := by
  simp only [fdd_delta, independent_poissonEvolution]
  rw [Finset.prod_comm, ← Finset.prod_mul_distrib]

theorem birthFDD_countingProbability (E : Environment) (x : ℕ) {m : ℕ}
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times) :
    CountingProbability (fdd (birth E) (delta x) (fun j => (times j : ℝ))) :=
  MarkovFunctions.fdd_countingProbability (birth E)
    (fun t ht a => birth_countingProbability E t ht a) (delta_countingProbability x)
    m _ (fun j => (times j).coe_nonneg) (fun _ _ hij => hmono hij)

/-- The normalized, actual probability mass function of a finite birth path. -/
def birthFDDPMF (E : Environment) (x : ℕ) {m : ℕ}
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times) : PMF (Fin (m+1) → ℕ) :=
  ⟨fun states => ENNReal.ofReal (fdd (birth E) (delta x) (fun j => (times j : ℝ)) states), by
    have hw := birthFDD_countingProbability E x times hmono
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg hw.1 hw.2.1, hw.2.2, ENNReal.ofReal_one]⟩

def birthFDDLaw (E : Environment) (x : ℕ) {m : ℕ}
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times) :
    Measure (Fin (m+1) → ℕ) := (birthFDDPMF E x times hmono).toMeasure

instance birthFDDLaw_probability (E : Environment) (x : ℕ) {m : ℕ}
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times) :
    IsProbabilityMeasure (birthFDDLaw E x times hmono) := by
  unfold birthFDDLaw
  infer_instance

@[simp] theorem birthFDDLaw_singleton (E : Environment) (x : ℕ) {m : ℕ}
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times) (states : Fin (m+1) → ℕ) :
    birthFDDLaw E x times hmono {states} =
      ENNReal.ofReal (fdd (birth E) (delta x) (fun j => (times j : ℝ)) states) :=
  PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

/-- Finite-dimensional laws are a measurable-event property of the supplied
actual process, with the same fdd definition used by the source statements. -/
def HasScanFDD (E : Environment) {N : ℕ} (x : Row N) (μ : Measure Ω)
    (X : ℝ≥0 → Ω → Row N) : Prop :=
  ∀ (m : ℕ) (times : Fin (m+1) → ℝ≥0), Monotone times →
    ∀ states : Fin (m+1) → Row N,
      μ {ω | (fun j => X (times j) ω) = states} =
        ENNReal.ofReal (fdd
          (fun t => poissonEvolution (KM.jointClock E N) (KM.scanStep E) t)
          (delta x) (fun j => (times j : ℝ)) states)

/-- The actual sampled coordinate vectors have a product probability law. -/
theorem ordered_coordinate_law (E : Environment) {N : ℕ} (x : Row N)
    (μ : Measure Ω) (X : ℝ≥0 → Ω → Row N)
    (hX : ∀ t, Measurable (X t)) (hFDD : HasScanFDD E x μ X)
    {m : ℕ} (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times) :
    μ.map (fun ω i j => X (times j) ω i) =
      Measure.pi (fun i => birthFDDLaw E (x i) times hmono) := by
  apply Measure.ext_of_singleton
  intro states
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _), Measure.pi_singleton]
  have he : (fun ω => fun i j => X (times j) ω i) ⁻¹' {states} =
      {ω | (fun j => X (times j) ω) = fun j i => states i j} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
    exact forall_comm
  rw [he, hFDD m times hmono, scan_fdd_factorization]
  simp only [birthFDDLaw_singleton]
  exact ENNReal.ofReal_prod_of_nonneg
    (fun i _ => (birthFDD_countingProbability E (x i) times hmono).1 _)

/-- Every coordinate's sampled law is the genuine normalized birth FDD law. -/
theorem coordinate_fdd_law (E : Environment) {N : ℕ} (x : Row N)
    (μ : Measure Ω) (X : ℝ≥0 → Ω → Row N)
    (hX : ∀ t, Measurable (X t)) (hFDD : HasScanFDD E x μ X)
    (i : Fin N) {m : ℕ} (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times) :
    μ.map (fun ω j => X (times j) ω i) = birthFDDLaw E (x i) times hmono := by
  have h := congrArg (fun ν : Measure (Fin N → Fin (m+1) → ℕ) =>
    ν.map (fun states => states i)) (ordered_coordinate_law E x μ X hX hFDD times hmono)
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    (measurePreserving_eval (fun i => birthFDDLaw E (x i) times hmono) i).map_eq] at h
  exact h

theorem ordered_coordinate_independence (E : Environment) {N : ℕ} (x : Row N)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → Row N)
    (hX : ∀ t, Measurable (X t)) (hFDD : HasScanFDD E x μ X)
    {m : ℕ} (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times) :
    iIndepFun (fun i ω j => X (times j) ω i) μ := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (by fun_prop :
    Measurable (fun ω j => X (times j) ω i)).aemeasurable)).mpr
  rw [ordered_coordinate_law E x μ X hX hFDD times hmono]
  congr 1
  funext i
  exact (coordinate_fdd_law E x μ X hX hFDD i times hmono).symm

/-- The literal sampled-event formula for every actual coordinate process. -/
theorem coordinate_fdd_probability (E : Environment) {N : ℕ} (x : Row N)
    (μ : Measure Ω) (X : ℝ≥0 → Ω → Row N)
    (hX : ∀ t, Measurable (X t)) (hFDD : HasScanFDD E x μ X)
    (i : Fin N) {m : ℕ} (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (states : Fin (m+1) → ℕ) :
    μ {ω | (fun j => X (times j) ω i) = states} =
      ENNReal.ofReal (fdd (birth E) (delta (x i)) (fun j => (times j : ℝ)) states) := by
  rw [← birthFDDLaw_singleton E (x i) times hmono states,
    ← coordinate_fdd_law E x μ X hX hFDD i times hmono,
    Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  rfl

/-- Full independence of the actual coordinate functions on real time. The
hypothesis is the constructed joint process's finite-dimensional event law;
the conclusion concerns entire coordinate paths, not endpoint weights. -/
theorem independent_coordinate_processes_of_fdd (E : Environment) {N : ℕ} (x : Row N)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → Row N)
    (hX : ∀ t, Measurable (X t)) (hFDD : HasScanFDD E x μ X) :
    iIndepFun (fun i ω (t : ℝ≥0) => X t ω i) μ := by
  apply iIndepFun.iIndepFun_process
    (X := fun (i : Fin N) (t : ℝ≥0) (ω : Ω) => X t ω i)
    (fun i t => (measurable_pi_apply i).comp (hX t))
  intro I J
  let U : Finset ℝ≥0 := (Finset.univ.biUnion J) ∪ {0}
  have hmem (i : I) (t : J i) : (t : ℝ≥0) ∈ U := by
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, t.property⟩)
  have hpos : U.card ≠ 0 := Nat.ne_of_gt (Finset.card_pos.mpr ⟨0, by simp [U]⟩)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  let e : Fin (m+1) ≃o U := U.orderIsoOfFin hm
  let times : Fin (m+1) → ℝ≥0 := fun k => (e k).val
  have hmono : Monotone times := fun _ _ h => e.monotone h
  have hfull := ordered_coordinate_independence E x μ X hX hFDD times hmono
  have hI := hfull.precomp (g := fun i : I => i.val) Subtype.val_injective
  have h := hI.comp
    (fun (i : I) (a : Fin (m+1) → ℕ) (t : J i) => a (e.symm ⟨t.val, hmem i t⟩))
    (fun i => by fun_prop)
  simpa only [Function.comp_def, times, OrderIso.apply_symm_apply] using h

end DetStructures.Path
