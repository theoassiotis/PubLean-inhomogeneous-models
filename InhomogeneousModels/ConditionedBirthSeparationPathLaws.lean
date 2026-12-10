module

public import InhomogeneousModels.ConditionedBirthSeparationPath
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! Equality of whole coordinate-path laws, with the product sigma algebra on
nonnegative real-time evaluations. This identifies the actual common-clock
scan with independent, particle-specific scalar pure-birth paths. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
attribute [local fun_prop] DetStructures.Path.measurable_timeState
open scoped BigOperators NNReal ENNReal
open Set Filter MeasureTheory ProbabilityTheory

namespace InhomogeneousModels.ConditionedBirthSeparation

/-- The evaluation law of the actual scalar birth path on nonnegative time. -/
def scalarPathLaw (b : Rates) (x : ℕ) : Measure (ℝ≥0 → ℕ) :=
  (scalarPathMeasure b x).map (fun ω (t : ℝ≥0) => DetStructures.Path.timeState t ω)

instance scalarPathLaw_probability (b : Rates) (x : ℕ) :
    IsProbabilityMeasure (scalarPathLaw b x) := by
  unfold scalarPathLaw
  infer_instance

/-- The whole evaluation law of coordinate `i` of the actual scan equals
the actual scalar pure-birth path law with rate field `b i`. -/
theorem scan_coordinate_path_law {n : ℕ} (b : Fin n → Rates) (x : Fin n → ℕ) (i : Fin n) :
    (scanPathMeasure b x).map
      (fun ω (t : ℝ≥0) => DetStructures.Path.timeState (α := Fin n → ℕ) t ω i) =
      scalarPathLaw (b i) (x i) := by
  apply IsProjectiveLimit.unique (P := fun I : Finset ℝ≥0 =>
    (scalarPathLaw (b i) (x i)).map I.restrict)
  · intro I
    let U : Finset ℝ≥0 := I ∪ {0}
    have hmem (t : I) : (t : ℝ≥0) ∈ U := Finset.mem_union_left _ t.property
    have hpos : U.card ≠ 0 := Nat.ne_of_gt (Finset.card_pos.mpr ⟨0, by simp [U]⟩)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    let e : Fin (m+1) ≃o U := U.orderIsoOfFin hm
    let times : Fin (m+1) → ℝ≥0 := fun k => (e k).val
    have hmono : Monotone times := fun _ _ h => e.monotone h
    let project : (Fin (m+1) → ℕ) → (I → ℕ) :=
      fun a t => a (e.symm ⟨t.val, hmem t⟩)
    have h := congrArg (fun ν : Measure (Fin (m+1) → ℕ) => ν.map project)
      ((scan_path_coordinate_fdd_law b x i times hmono).trans
        (scalar_path_fdd_law (b i) (x i) times hmono).symm)
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)] at h
    change ((scanPathMeasure b x).map
      (fun ω (t : ℝ≥0) => DetStructures.Path.timeState (α := Fin n → ℕ) t ω i)).map I.restrict =
      ((scalarPathMeasure (b i) (x i)).map
        (fun ω (t : ℝ≥0) => DetStructures.Path.timeState t ω)).map I.restrict
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    simpa only [project, Function.comp_def, times, OrderIso.apply_symm_apply,
      Finset.restrict_def] using h
  · intro I
    rfl

/-- Equality of the entire coordinate-evaluation path law to the product
of the actual scalar birth-path laws, each with its own clock. -/
theorem scan_path_law_eq_product {n : ℕ} (b : Fin n → Rates) (x : Fin n → ℕ) :
    (scanPathMeasure b x).map
      (fun ω i (t : ℝ≥0) => DetStructures.Path.timeState (α := Fin n → ℕ) t ω i) =
      Measure.pi (fun i => scalarPathLaw (b i) (x i)) := by
  have h := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (by fun_prop :
    Measurable (fun ω (t : ℝ≥0) =>
      DetStructures.Path.timeState (α := Fin n → ℕ) t ω i)).aemeasurable)).mp
    (scan_independent_coordinate_processes b x)
  rw [h]
  congr 1
  funext i
  exact scan_coordinate_path_law b x i

/-- An explicit realization of the same law by the product of the actual
scalar clock-and-skeleton sample measures. -/
theorem scan_path_law_eq_independent_scalar_paths {n : ℕ}
    (b : Fin n → Rates) (x : Fin n → ℕ) :
    (scanPathMeasure b x).map
      (fun ω i (t : ℝ≥0) => DetStructures.Path.timeState (α := Fin n → ℕ) t ω i) =
      (Measure.pi (fun i => scalarPathMeasure (b i) (x i))).map
        (fun ω i (t : ℝ≥0) => DetStructures.Path.timeState t (ω i)) := by
  rw [Measure.pi_map_pi (fun i => (by fun_prop : Measurable
    (fun ω (t : ℝ≥0) => DetStructures.Path.timeState t ω)).aemeasurable)]
  exact scan_path_law_eq_product b x

end InhomogeneousModels.ConditionedBirthSeparation
