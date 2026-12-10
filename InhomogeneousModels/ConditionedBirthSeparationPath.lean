module

public import InhomogeneousModels.ConditionedBirthSeparationIndependent
public import DetStructures.Path.Continuous.FDD

/-! Full finite-dimensional laws and independence for the actual unrestricted
scan path with a different rate field for each particle. Scalar paths retain
their own uniformization clocks; the common scan clock is not assumed to be
the scalar clock. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
attribute [local fun_prop] DetStructures.Path.measurable_timeState
open scoped BigOperators NNReal ENNReal
open Set Filter MeasureTheory ProbabilityTheory

namespace InhomogeneousModels.ConditionedBirthSeparation

/-- The actual common-clock scan path measure, before chamber killing. -/
def scanPathMeasure {n : ℕ} (b : Fin n → Rates) (x : Fin n → ℕ) :
    Measure (DetStructures.Path.Sample (Fin n → ℕ)) :=
  DetStructures.Path.pathMeasure (ConditionedBirth.clock b) (ConditionedBirth.scanStep b)
    (ConditionedBirth.scanStep_countingProbability b) x

instance scanPathMeasure_probability {n : ℕ} (b : Fin n → Rates) (x : Fin n → ℕ) :
    IsProbabilityMeasure (scanPathMeasure b x) :=
  DetStructures.Path.pathMeasure_probability (ConditionedBirth.clock_pos b) _ _ _

/-- The actual scalar birth path, with its particle-specific clock `upper+1`. -/
def scalarPathMeasure (b : Rates) (x : ℕ) : Measure (DetStructures.Path.Sample ℕ) :=
  DetStructures.Path.pathMeasure (b.upper + 1) (DetStructures.birthStep b.toDetEnvironment)
    (DetStructures.birthStep_countingProbability b.toDetEnvironment) x

instance scalarPathMeasure_probability (b : Rates) (x : ℕ) :
    IsProbabilityMeasure (scalarPathMeasure b x) :=
  DetStructures.Path.pathMeasure_probability (by linarith [b.upper_pos]) _ _ _

theorem scan_poisson_eq_product_birth {n : ℕ} (b : Fin n → Rates) {t : ℝ}
    (ht : 0 ≤ t) (x y : Fin n → ℕ) :
    DetStructures.poissonEvolution (ConditionedBirth.clock b) (ConditionedBirth.scanStep b) t x y =
      ∏ i, DetStructures.birth (b i).toDetEnvironment t (x i) (y i) := by
  calc
    _ = ∏ i, birthMass (b i) t (x i) (y i) := scan_poisson_eq_product b ⟨t, ht⟩ x y
    _ = _ := ?_
  apply Finset.prod_congr rfl
  intro i _
  exact (detBirth_eq_birthMass (b i) t ht _ _).symm

/-- The scan FDD factors into the genuine scalar birth FDDs. This includes a
positive first observation time and repeated observation times. -/
theorem scan_fdd_factorization {n m : ℕ} (b : Fin n → Rates) (x : Fin n → ℕ)
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (states : Fin (m+1) → Fin n → ℕ) :
    DetStructures.fdd
      (DetStructures.poissonEvolution (ConditionedBirth.clock b) (ConditionedBirth.scanStep b))
      (DetStructures.delta x) (fun j => (times j : ℝ)) states =
      ∏ i, DetStructures.fdd (DetStructures.birth (b i).toDetEnvironment)
        (DetStructures.delta (x i)) (fun j => (times j : ℝ)) (fun j => states j i) := by
  simp only [DetStructures.Path.fdd_delta]
  calc
    _ = (∏ i, DetStructures.birth (b i).toDetEnvironment (times 0) (x i) (states 0 i)) *
        ∏ j : Fin m, ∏ i, DetStructures.birth (b i).toDetEnvironment
          ((times j.succ : ℝ) - times j.castSucc) (states j.castSucc i) (states j.succ i) := by
      apply congrArg₂ (· * ·)
      · exact scan_poisson_eq_product_birth b (times 0).property x (states 0)
      · apply Finset.prod_congr rfl
        intro j _
        exact scan_poisson_eq_product_birth b
          (sub_nonneg.mpr (show (times j.castSucc : ℝ) ≤ times j.succ from
            hmono j.castSucc_le_succ)) (states j.castSucc) (states j.succ)
    _ = _ := by rw [Finset.prod_comm, ← Finset.prod_mul_distrib]

/-- Observing all particles at ordered times has the product of their
normalized scalar birth FDD laws. No independence hypothesis is supplied. -/
theorem scan_path_ordered_coordinate_law {n m : ℕ} (b : Fin n → Rates)
    (x : Fin n → ℕ) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times) :
    (scanPathMeasure b x).map (fun ω i j => DetStructures.Path.timeState (α := Fin n → ℕ) (times j) ω i) =
      Measure.pi (fun i => DetStructures.Path.birthFDDLaw (b i).toDetEnvironment
        (x i) times hmono) := by
  apply Measure.ext_of_singleton
  intro states
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _), Measure.pi_singleton]
  have he : (fun ω => fun i j => DetStructures.Path.timeState (α := Fin n → ℕ) (times j) ω i) ⁻¹' {states} =
      {ω | (fun j => DetStructures.Path.timeState (times j) ω) = fun j i => states i j} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
    exact forall_comm
  rw [he]
  change DetStructures.Path.pathMeasure _ _ _ _ _ = _
  rw [DetStructures.Path.pathMeasure_fdd (ConditionedBirth.clock_pos b) _ _ _ times hmono,
    scan_fdd_factorization b x times hmono]
  simp only [DetStructures.Path.birthFDDLaw_singleton]
  exact ENNReal.ofReal_prod_of_nonneg
    (fun i _ => (DetStructures.Path.birthFDD_countingProbability
      (b i).toDetEnvironment (x i) times hmono).1 _)

theorem scan_path_coordinate_fdd_law {n m : ℕ} (b : Fin n → Rates)
    (x : Fin n → ℕ) (i : Fin n) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times) :
    (scanPathMeasure b x).map (fun ω j => DetStructures.Path.timeState (α := Fin n → ℕ) (times j) ω i) =
      DetStructures.Path.birthFDDLaw (b i).toDetEnvironment (x i) times hmono := by
  have h := congrArg (fun ν : Measure (Fin n → Fin (m+1) → ℕ) =>
    ν.map (fun states => states i)) (scan_path_ordered_coordinate_law b x times hmono)
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    (measurePreserving_eval (fun i => DetStructures.Path.birthFDDLaw
      (b i).toDetEnvironment (x i) times hmono) i).map_eq] at h
  exact h

theorem scalar_path_fdd_law (b : Rates) (x : ℕ) {m : ℕ}
    (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times) :
    (scalarPathMeasure b x).map (fun ω j => DetStructures.Path.timeState (times j) ω) =
      DetStructures.Path.birthFDDLaw b.toDetEnvironment x times hmono := by
  apply Measure.ext_of_singleton
  intro states
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _),
    DetStructures.Path.birthFDDLaw_singleton]
  exact DetStructures.Path.pathMeasure_fdd (by linarith [b.upper_pos]) _ _ _ times hmono states

/-- Literal full finite-cylinder factorization against the actual scalar
birth paths, with one scalar clock per coordinate. -/
theorem scan_path_finite_cylinder_product {n m : ℕ} (b : Fin n → Rates)
    (x : Fin n → ℕ) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times)
    (states : Fin (m+1) → Fin n → ℕ) :
    scanPathMeasure b x {ω | (fun j => DetStructures.Path.timeState (times j) ω) = states} =
      ∏ i, scalarPathMeasure (b i) (x i)
        {ω | (fun j => DetStructures.Path.timeState (times j) ω) = fun j => states j i} := by
  have h := congrArg (fun ν : Measure (Fin n → Fin (m+1) → ℕ) =>
    ν {fun i j => states j i}) (scan_path_ordered_coordinate_law b x times hmono)
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _), Measure.pi_singleton] at h
  have he : (fun ω => fun i j => DetStructures.Path.timeState (α := Fin n → ℕ) (times j) ω i) ⁻¹'
      {fun i j => states j i} =
      {ω | (fun j => DetStructures.Path.timeState (times j) ω) = states} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
    exact forall_comm
  rw [he] at h
  rw [h]
  apply Finset.prod_congr rfl
  intro i _
  rw [← scalar_path_fdd_law (b i) (x i) times hmono,
    Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  rfl

theorem scan_path_ordered_coordinate_independence {n m : ℕ} (b : Fin n → Rates)
    (x : Fin n → ℕ) (times : Fin (m+1) → ℝ≥0) (hmono : Monotone times) :
    iIndepFun (fun i ω j => DetStructures.Path.timeState (α := Fin n → ℕ) (times j) ω i) (scanPathMeasure b x) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (by fun_prop :
    Measurable (fun ω j => DetStructures.Path.timeState (α := Fin n → ℕ) (times j) ω i)).aemeasurable)).mpr
  rw [scan_path_ordered_coordinate_law b x times hmono]
  congr 1
  funext i
  exact (scan_path_coordinate_fdd_law b x i times hmono).symm

/-- Whole coordinate processes on nonnegative real time are independent
under the actual scan law, for arbitrary particle-dependent rate fields. -/
theorem scan_independent_coordinate_processes {n : ℕ} (b : Fin n → Rates) (x : Fin n → ℕ) :
    iIndepFun (fun i ω (t : ℝ≥0) => DetStructures.Path.timeState (α := Fin n → ℕ) t ω i) (scanPathMeasure b x) := by
  apply iIndepFun.iIndepFun_process
    (X := fun (i : Fin n) (t : ℝ≥0) (ω : DetStructures.Path.Sample (Fin n → ℕ)) =>
      DetStructures.Path.timeState (α := Fin n → ℕ) t ω i)
    (fun i t => (measurable_pi_apply i).comp (DetStructures.Path.measurable_timeState t))
  intro I J
  let U : Finset ℝ≥0 := (Finset.univ.biUnion J) ∪ {0}
  have hmem (i : I) (t : J i) : (t : ℝ≥0) ∈ U :=
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, t.property⟩)
  have hpos : U.card ≠ 0 := Nat.ne_of_gt (Finset.card_pos.mpr ⟨0, by simp [U]⟩)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  let e : Fin (m+1) ≃o U := U.orderIsoOfFin hm
  let times : Fin (m+1) → ℝ≥0 := fun k => (e k).val
  have hmono : Monotone times := fun _ _ h => e.monotone h
  have hfull := scan_path_ordered_coordinate_independence b x times hmono
  have hI := hfull.precomp (g := fun i : I => i.val) Subtype.val_injective
  have h := hI.comp
    (fun (i : I) (a : Fin (m+1) → ℕ) (t : J i) => a (e.symm ⟨t.val, hmem i t⟩))
    (fun i => by fun_prop)
  simpa only [Function.comp_def, times, OrderIso.apply_symm_apply] using h

end InhomogeneousModels.ConditionedBirthSeparation
